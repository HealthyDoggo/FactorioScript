module Types where

import AST -- imported for TypeAnns
import qualified Data.Text as T -- imported for text manipulation in prettyPrint
import Data.Map

newtype TyVar = TV T.Text -- unsolved type e.g. type a; could be anything
    deriving (Show, Eq, Ord)

data Type
    = TVar TyVar -- unsolved type variable
    | TInt -- integer
    | TBool -- boolean
    | TArr Type Type -- TArr = type arrow. reads as Type -> Type for functions
    deriving (Show, Eq)

{- Reads as or any [a, b], expression is type a -> b for example. Key to polymorphism. 
For non-generalised expressions, the list of general variables will be empty. -}
data Scheme = Forall [TyVar] Type
    deriving (Show, Eq)

type Subst = Map TyVar Type -- map of solved type variables to types
newtype TypeEnv = TypeEnv (Map Name Scheme) -- map of variables to their type expressions

{- For now, our TypeErrors (TEs) are stored simply like this. In the future, if a system is built to 
locate the origins of TEs, then perhaps this will be changed to a record with context and kind -}
data TypeError
    = Mismatch Type Type -- variable is solved to 2 different types
    | InfiniteType TyVar Type -- e.g. omega combinator - f x = x x - cannot be resolved in HM
    | UnboundVariable Name -- self-explanatory.
    deriving (Show, Eq)

annToType :: TypeAnn -> Type -- converts type annotations from i/o to type literals
annToType AnnInt  = TInt
annToType AnnBool = TBool

prettyPrint :: Type -> T.Text -- primarily for debugging and error msgs, pretty print types
prettyPrint TInt                    = "Int"
prettyPrint TBool                   = "Bool"
prettyPrint (TVar (TV t))           = t
prettyPrint (TArr arg@(TArr _ _) y) = T.concat ["(", prettyPrint arg, ")", " -> ", prettyPrint y] 
-- above to show associativity when functions passed as arguments, e.g. (a -> b) -> c -> d
prettyPrint (TArr x y)              = T.concat [prettyPrint x, " -> ", prettyPrint y] -- e.g. a -> b

extend :: TypeEnv -> (Name, Scheme) -> TypeEnv
extend (TypeEnv e) (n, s) = TypeEnv (insert n s e)

remove :: TypeEnv -> Name -> TypeEnv
remove (TypeEnv e) n = TypeEnv (delete n e)

lookupEnv :: Name -> TypeEnv -> Maybe Scheme
lookupEnv n (TypeEnv e) = Data.Map.lookup n e -- Data.Map specified to avoid Prelude clash

emptyEnv :: TypeEnv
emptyEnv = TypeEnv empty

nullSubst :: Subst
nullSubst = empty

compose :: Subst -> Subst -> Subst -- i.e. produce the subsitutiton formed by applying 2 substitutions
s1 `compose` s2 = Data.Map.map (apply s1) s2 `union` s1 -- union of s1 applied to s2 and s1.
{- compose = apply s2 then s1. here, we apply s1 to s2 to handle cases where e.g. a variable
in s2 is solved for in s1, and then we do the union of this with the new substitution s1. it's
newer, so we do not apply s2 to it. -}
