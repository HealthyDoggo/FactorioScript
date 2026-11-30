module Infer where

import Types
import Subst
import AST
import Control.Monad.State
import Control.Monad.Except
import qualified Data.Set as Set
import qualified Data.Map as Map
import Data.Text (pack)
import Control.Monad ( foldM )


type Infer = ExceptT TypeError (State Int) -- Int is carried in a state so it can be incremented to stay unique
{- The above Monad describes a computation that either fails, returning Left (a TypeError) or returns the passed type.
Therefore, Infer Type describes a computation that either throws a TypeError or returns a Type. 
State Int is here as the original monad. If the operation couldn't fail, it would be State Int Type.
Now, instead, it is something roughly like State Int (Either TypeError Type). -}

-- function for running type logic in the Infer monad
runInfer :: Infer a -> Either TypeError a
runInfer m = evalState {- runs within state -} (runExceptT m) {- run within ExceptT -} 0 {- start counter at 0 -}
--------------------------------------------
-- helpers for inference
-------------------------------------------
fresh :: Infer Type -- new type variable creation
fresh = do
    n <- get -- get counter from state
    put (n + 1) -- add 1 to counter and put on state
    return (TVar (TV ("t" <> pack (show n)))) -- basically just returns "t{counter}." Building text from int is annoying.

lookupVar :: Name -> TypeEnv -> Infer Type
lookupVar n env = case lookupEnv n env of
    Nothing -> throwError $ UnboundVariable n
    Just s  -> instantiate s -- s is a scheme, as mapped by environment

instantiate :: Scheme -> Infer Type -- create new set of TVs for calling of generalised statement
instantiate (Forall vs t) = do
    tvs <- mapM (const fresh) vs
    {- above line takes some explaining. mapM applies a monadic expression to each element of an iterable; 
    const fresh curries to return a function that always returns fresh as const ignores second arg.
    Essentially, it creates the scheme with fresh variables where the existing names were. This is used for polymorphism,
    so that each use of a variable gets a new type variable which allows its type to change on each use (polymorphism). -}
    let s = Map.fromList (zip vs tvs) -- map from variables to fresh type variables
    return (apply s t) -- applies the substitution of var:tvar to the scheme. 

generalise :: TypeEnv -> Type -> Scheme -- generalise a type scheme, making it forall
generalise e t = Forall vs t
    where vs = Set.toList $ ftv t `Set.difference` ftv e
{- This one too. ftv = free type variables. vs is the difference of the overall environment and the current type of 
FTVs. This is this way to ensure that if something is elsewhere bound it's not generalised over in the current expr. 
At the time of calling, that expression is committed to a type. It is not the caller's choice what that is. -}

binopType :: Binop -> (Type, Type, Type) -- 2 args & result
binopType op = case opClass op of -- lists singletoned in AST so that new ops can be added in 1 place (hopefully).
    Arith   -> (TInt, TInt, TInt) -- Int op Int -> Int
    Compare -> (TInt, TInt, TBool) -- Int op Int -> Bool
    BLogic   -> (TBool, TBool, TBool) -- Bool op Bool -> Bool

unopType :: Unop -> (Type, Type) -- arg and result
unopType Not = (TBool, TBool)
unopType Neg = (TInt, TInt)

bind :: TyVar -> Type -> Infer Subst -- bind a type variable to a solved type. 'x is y'
bind a t | t == TVar a      = return nullSubst -- substituting a for a.
         | occursCheck a t  = throwError $ InfiniteType a t -- e.g. f x = x x, creates infinitely recursive types with substitution
         | otherwise        = return $ Map.singleton a t


unify :: Type -> Type -> Infer Subst -- 
unify (l `TArr` r) (l' `TArr` r')   = do
    s1 <- unify l l' -- attempt to unify argument types
    s2 <- unify (apply s1 r) (apply s1 r') -- attempt to unify results given what we know of the arguments now
    return (s2 `compose` s1) -- return result of applying s1 then s2.
unify (TVar a) t = bind a t -- binding a type to a variable.
unify t (TVar a) = bind a t
unify TInt TInt = return nullSubst -- binding a lit to a lit, nothing.
unify TBool TBool = return nullSubst
unify t1 t2 = throwError $ Mismatch t1 t2 -- remaining case where types cannot be the same (e.g. TInt, TBool or TInt and a function)



--------------------------------------------
-- inference functions
--------------------------------------------

infer :: TypeEnv -> Expr -> Infer (Subst, Type) -- infer the type of an expression given environment.
infer e x = case x of

    Var n                   -> do
        t <- lookupVar n e -- has to be do notation to change t to a type from Infer Type
        return (nullSubst, t) -- return wraps in infer. learned nothing so nullSubst. must be Infer (Subst, Type)
    

    Lit (LInt _)            -> return (nullSubst, TInt)
    Lit (LBool _)           -> return (nullSubst, TBool)


    App f a                 -> do
        tv <- fresh
        (sf, tf) <- infer e f
        (sa, ta) <- infer (apply sf e) a
        s'       <- unify (apply sa tf) (TArr ta tv) -- tv is our unsolved variable here
        -- unify the type of the function with what we require it to be for the argument, which is type arg -> anything.
        return (s' `compose` sa `compose` sf, apply s' tv) -- sf, then sa, then s' for args; then solve tv using sub.
        -- also note that only s' is applied to tv because it's the only substitution that has seen it.

    BinOp op l r            -> do
        let (argTL, argTR, resT) = binopType op
        (sl, tl) <- infer e l
        (sr, tr) <- infer (apply sl e) r
        tv <- fresh -- create fresh variable to represent expression as a whole
        s' <- unify (tl `TArr` (tr `TArr` tv)) (argTL `TArr` (argTR `TArr` resT)) -- unify l -> r -> ? with op type
        return (s' `compose` sr `compose` sl, apply s' tv) -- essentially returns error or resT

    UnOp op arg             -> do
        let (argT, resT) = unopType op  -- let as plain value
        (sa, ta) <- infer e arg         -- arrow as monadic action
        s' <- unify ta argT -- unify known and needed arg types to produce substitution
        return (s' `compose` sa, resT)

    If cond tr fl           -> do
        (sc, tc) <- infer e cond
        (st, tt) <- infer (apply sc e) tr
        (sf, tf) <- infer (apply (st `compose` sc) e) fl -- all substitutions applied to env.
        sc' <- unify tc TBool -- type of condition should be bool.
        s' <- unify tt tf -- return types of each branch should be the same.
        return (s' `compose` sc' `compose` sf `compose` st `compose` sc, apply s' tt)

    Let binding body    -> do
        (sd, ed) <- inferGroup e binding -- this returns a TypeEnv not a type as it is a list of definitions
        (sb, tb) <- infer (apply sd ed) body
        return (sb `compose` sd, tb)

    Pragma _ expr           -> infer e expr   

inferDef :: TypeEnv -> Def -> Infer (Subst, Type)
inferDef e d = do
    ptvs <- mapM (const fresh) (defParams d) -- create fresh parameter type variables
    let e' = foldl extend e [ (n, Forall [] t ) | (n, t) <- zip (defParams d) ptvs] -- extend environment with the PTVs zipped with their var names
    (s, tb) <- infer e' (defBody d) -- infer the binding body
    return (s, foldr TArr tb (apply s ptvs)) -- fold from right rather than left so goes through all params then result type

inferGroup :: TypeEnv -> Binding -> Infer (Subst, TypeEnv)
{- Given we are taking a binding here, we need to handle the possibility of recursion. Without placeholders, infer would run infinitely trying to infer f when it is referenced within itself. So here,
we give it a placeholder type variable so that it gets resolved to something when it is called upon. In valid recursive functions, this will eventually be unified based on how the output is used.
This allows for the possibility of infinite types, which is why the occurs check is necessary to catch these. -}
inferGroup e (Binding rec defs) = do
    -- if recursive, each definition gets a fresh type now
    tvs <- if rec then mapM (const fresh) defs else return [] -- note that return just wraps in monad, doesn't end function a la python

    -- zip stops at shorter list, preventing this from making unwanted changes with empty tvs
    let e' = foldl extend e [ (defName d, Forall [] t) | (d, t) <- zip defs tvs ] -- foldl because extend takes one arg.
    -- "let new typeenv = old env extended by a scheme for a (for now) non-generalised type t (from tvs) and name d (from incoming defs list)"

    -- helper to: inferDef, apply its substitution to the env, and add to our list of types
    let step (s, ts) d = do
            (sd, td) <- inferDef (apply s e') d
            return (sd `compose` s, ts ++ [td])

    (subst, types) <- foldM step (nullSubst, []) defs


    -- now, what we learned has to be applied to all types in case we learned about a function's type in its usage in a mutual recursion e.g.

    -- helper to unify all substituted types and the placeholder variables from earlier. This ensures that function's types are linked to their placeholders
    let substApp s (tv, t) = do
            s' <- unify (apply s tv) (apply s t) -- apply substitution to prevent stale types from being used and overgeneralised falsely
            return (s' `compose` s)
    
    subst' <- foldM substApp subst (zip tvs types)


    let types' = apply subst' types
        env = apply subst' e
        schemes = map (generalise env) types'
        finalEnv = foldl extend env (zip (map defName defs) schemes)
    
    return (subst', finalEnv)
    

--------------------------------------------
-- more
--------------------------------------------

inferProgram :: Program -> Either TypeError TypeEnv -- essentially the main() function of inference
inferProgram p = runInfer (go emptyEnv p)


go :: TypeEnv -> Program -> Infer TypeEnv
go env []                       = return env
go env (TopBinding b : rest)    = do
    (s, e') <- inferGroup env b
    go (apply s e') rest

go env (TopDecl d : rest)       = do
    let e' = extend env (ioName d, Forall [] (annToType $ ioType d))
    go e' rest


