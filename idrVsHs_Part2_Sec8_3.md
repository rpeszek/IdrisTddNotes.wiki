>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sec8_3.idr](../blob/master/src/Part2/Sec8_3.lhs)  
>_Source lhs program:_ [/src/Part2/Sec8_3.lhs](../blob/master/src/Part2/Sec8_3.lhs)

Section 8.3 Dec/DecEq vs Haskell
================================
This note is about Idris Dec type and DecEq interface and mimicking these in Haskell.

Idris code example
------------------  
```Idris
module Part2.Sec8_3
import Data.Vect

{-
data Dec : (prop : Type) -> Type where
     Yes : (prf : prop) -> Dec prop
     No  : (contra : prop -> Void) -> Dec prop

interface DecEq ty where
            decEq : (val1 : ty) -> (val2 : ty) -> Dec (val1 = val2)
-}

{- Redone example from 8.1 -}
exactLength : (len : Nat) -> (input : Vect m a) -> Maybe (Vect len a)
exactLength {m} len input = case decEq m len of
         Yes Refl => Just input
         No contra => Nothing

{- Just for Fun, This code shows code for instance of DecEq -}
data MyPair a b = MkMyPair a b

secondUnequal :  {a1 : a, a2 : a, b1 : b, b2 : b} -> (a1 = a2) -> (contra : (b1 = b2) -> Void) ->  (MkMyPair a1 b1 = MkMyPair a2 b2) -> Void
secondUnequal Refl contra Refl = contra Refl

{- Seems to know that it does not even need to check the second param! -}
firstUnequal : (contra : (a1 = a2) -> Void) -> (MkMyPair a1 b1 = MkMyPair a2 b2) -> Void
firstUnequal contra Refl = contra Refl

(DecEq a, DecEq b) => DecEq (MyPair a b) where
   decEq (MkMyPair a1 b1) (MkMyPair a2 b2) = case decEq a1 a2 of 
        Yes Refl => case decEq b1 b2 of
            Yes Refl => Yes Refl
            No contra => No (secondUnequal Refl contra)
        No contra => No (firstUnequal contra)
```


Compared to Haskell
-------------------

```Haskell
 {-# LANGUAGE 
     TypeOperators
   , GADTs
   , TypeFamilies
   , DataKinds
   , PolyKinds
   -- , ScopedTypeVariables
   , KindSignatures
   , EmptyCase
 #-}
 {-# OPTIONS_GHC -fwarn-incomplete-patterns #-}

 module Part2.Sec8_3 where
 import Data.Type.Equality
 import Data.Kind (Type)
 import Data.Void
 import Util.NonLitsNatAndVector

 data Dec (prop :: Type) where
    Yes :: prop -> Dec prop
    No  :: (prop -> Void) -> Dec prop

 class DecEq (ty :: k -> Type) where
      decEq :: ty a -> ty b -> Dec (ty a :~: ty b)

 congSS :: (SNat n :~: SNat m) -> (SNat ('S n) :~: SNat ('S m))
 congSS Refl = Refl

 revSS :: (SNat ('S n) :~: SNat ('S m)) -> (SNat n :~: SNat m)
 revSS Refl = Refl

```

There is no impossible keyword in Haskell
To avoid: The type signature for `zSIsNotSS` lacks an accompanying binding
Empty pattern match is currently not accepted. This is a known issue 
[#3927]

```Haskell
 zSIsNotSS :: SNat n -> (SNat 'Z :~: SNat ('S n)) -> Void
 -- zSIsNotSS = undefined

 instance DecEq SNat where
      decEq SZ SZ = Yes Refl
      decEq SZ (SS k) = No $ zSIsNotSS k
      decEq (SS k) SZ = No $ zSIsNotSS k . sym
      decEq (SS k1) (SS k2) = let recv = decEq k1 k2
                               in case recv of 
                                   Yes prf -> Yes $ congSS prf
                                   No contra -> No $ contra . revSS

 exactLength :: SNat len -> Vect m a -> Maybe (Vect len a) 
 exactLength len vect = case decEq (vlength vect) len of
         Yes Refl -> Just vect
         No _ -> Nothing
```

ghci:
```
*Part2.Sec8_3> exactLength (SS SZ) $ "t" :::  Nil
Just ("t" ::: Nil)
```
Providing DecEq instance of MyPair would be harder because I would need type level representation of
constituent values.  Possible direction is to define `decEq` as type family as in [idrVsHs_Part2_Sec9_1].
