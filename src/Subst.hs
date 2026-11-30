module Subst where
import Types 
import qualified Data.Map as Map
import qualified Data.Set as Set


class Substitutable a where
    apply :: Subst -> a -> a -- e.g. applying a type substitution to a type will yield a type
    ftv   :: a -> Set.Set TyVar -- free type vars will always be a set of tvars
-- free type variables are those which are not quantified within an environment but are affected by outside input.

-- we have these various instances of Substitutable so the same function name, apply, can be used for all substitutions.
instance Substitutable Type where
    apply _ TInt                = TInt -- applying any subst to a base type just returns that type.
    apply _ TBool               = TBool
    apply s t@(TVar a)          = Map.findWithDefault t a s -- find type of variable in map, default to the unsolved TVar type.
    apply s (t1 `TArr` t2)      = apply s t1 `TArr` apply s t2 -- apply substitution to argument and return val

    ftv TInt                    = Set.empty -- no free type variables in a base type
    ftv TBool                   = Set.empty
    ftv (TVar a)                = Set.singleton a
    ftv (t1 `TArr` t2)          = ftv t1 `Set.union` ftv t2

instance Substitutable Scheme where
    -- Forall quantifies a value to whatever is passed. Therefore, these are still quantified and not FTVs.
    apply s (Forall as t)   = Forall as $ apply s' t
                              where s' = foldr Map.delete s as -- remove foralls from substitution

    ftv (Forall as t)       = ftv t `Set.difference` Set.fromList as -- generalised vars are not free type variables.

instance Substitutable a => Substitutable [a] where
    apply = fmap . apply -- apply sustitution to each value in a list

    ftv   = foldr (Set.union . ftv) Set.empty -- fold into several set unions with Set.emtpy as foldr's starting value

instance Substitutable TypeEnv where

    apply s (TypeEnv env)   = TypeEnv $ Map.map (apply s) env -- apply s produces a curried function that is applied to each element of the map's values.
    ftv (TypeEnv env)       = ftv $ Map.elems env -- goes to list of types

occursCheck :: Substitutable a => TyVar -> a -> Bool -- i.e. for any substitutable a, this is TyVar -> a -> Bool
occursCheck a t = a `Set.member` ftv t -- check if a is a member of t to avoid infinite type construction
{- note that the above is ftv t because it is a type not a forall so all vars are free. This is written with Substitutable a
just for generalisation purposes as it does, technically, work on all members of the substitutable class as it just calls ftv. -}
-- an example: f x = x x. type of x = a. x is used as an arg for a, so a = a -> b. substitute a, a = (a -> b) -> b, infinitely recurses.

compose :: Subst -> Subst -> Subst -- i.e. produce the subsitutiton formed by applying 2 substitutions
s1 `compose` s2 = Map.map (apply s1) s2 `Map.union` s1 -- union of s1 applied to s2 and s1.
{- compose = apply s2 then s1. here, we apply s1 to s2 to handle cases where e.g. a variable
in s2 is solved for in s1, and then we do the union of this with the new substitution s1. it's
newer, so we do not apply s2 to it. -}


