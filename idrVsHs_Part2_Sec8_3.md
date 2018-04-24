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
    TemplateHaskell
   , TypeOperators
   , GADTs
   , TypeFamilies
   , DataKinds
   , PolyKinds
   , KindSignatures
   , EmptyCase
   , TypeSynonymInstances -- needed for DecEq instance of singletons SNat
   , ScopedTypeVariables -- singletons need it
   -- , TypeInType
   , UndecidableInstances -- fancy DecEq instance for MyPair needs it
 #-}
 {-# OPTIONS_GHC -fwarn-incomplete-patterns #-}

 module Part2.Sec8_3 where
 import Data.Type.Equality
 import Data.Kind (Type)
 import Data.Void
 import qualified Util.NonLitsNatAndVector as V1
 import qualified Util.SingVector as V2
 import Data.Singletons
 import Data.Singletons.TH
```

`DecEq` 
------

```Haskell
 data Dec (prop :: Type) where
    Yes :: prop -> Dec prop
    No  :: (prop -> Void) -> Dec prop

 instance Show (Dec a) where
   show (Yes _) = "Yes"
   show (No _) = "No"

 class DecEq (ty :: k -> Type) where
      decEq :: ty a -> ty b -> Dec (ty a :~: ty b)

 instance DecEq V1.SNat where
      decEq V1.SZ V1.SZ = Yes Refl
      decEq V1.SZ (V1.SS k) = No $ zSIsNotSS k
      decEq (V1.SS k) V1.SZ = No $ zSIsNotSS k . sym
      decEq (V1.SS k1) (V1.SS k2) = let recv = decEq k1 k2
                               in case recv of 
                                   Yes prf -> Yes $ congSS prf
                                   No contra -> No $ contra . revSS

 congSS :: (V1.SNat n :~: V1.SNat m) -> (V1.SNat ('V1.S n) :~: V1.SNat ('V1.S m))
 congSS Refl = Refl

 revSS :: (V1.SNat ('V1.S n) :~: V1.SNat ('V1.S m)) -> (V1.SNat n :~: V1.SNat m)
 revSS Refl = Refl

 {-! Empty case match -}
 zSIsNotSS :: V1.SNat n -> (V1.SNat 'V1.Z :~: V1.SNat ('V1.S n)) -> Void
 zSIsNotSS _ x = case x of { }
```

`exactLength` example
---------------------

```Haskell
 exactLength :: V1.SNat len -> V1.Vect m a -> Maybe (V1.Vect len a) 
 exactLength len vect = case decEq (V1.vlength vect) len of
         Yes Refl -> Just vect
         No _ -> Nothing
```

ghci:
```
*Part2.Sec8_3> exactLength (SS SZ) $ "t" :::  Nil
Just ("t" ::: Nil)
```

`DecEq` singletons
------------------
The `singletons` version is identical (note the fancy instance declaration that Haskell accepts)

```Haskell
 instance DecEq (Sing :: V2.Nat -> Type) where
      decEq V2.SZ V2.SZ = Yes Refl
      decEq V2.SZ (V2.SS k) = No $ zSIsNotSS' k
      decEq (V2.SS k) V2.SZ = No $ zSIsNotSS' k . sym
      decEq (V2.SS k1) (V2.SS k2) = let recv = decEq k1 k2
                               in case recv of 
                                   Yes prf -> Yes $ congSS' prf
                                   No contra -> No $ contra . revSS'

 congSS' :: (V2.SNat n :~: V2.SNat m) -> (V2.SNat ('V2.S n) :~: V2.SNat ('V2.S m))
 congSS' Refl = Refl

 revSS' :: (V2.SNat ('V2.S n) :~: V2.SNat ('V2.S m)) -> (V2.SNat n :~: V2.SNat m)
 revSS' Refl = Refl

 zSIsNotSS' :: V2.SNat n -> (V2.SNat 'V2.Z :~: V2.SNat ('V2.S n)) -> Void
 zSIsNotSS' _ x = case x of { }
```

ghci:
```
*Part2.Sec8_3> decEq V2.s1 V2.s2
No
*Part2.Sec8_3> decEq V2.s1 V2.s1
Yes
```
The above instance could be replaced with `instance DecEq V2.SNat where`.   
ghci:
```
*Part2.Sec8_3> :info V2.SNat
type V2.SNat = Sing :: V2.Nat -> *
```

`SingKind` version of `DecEq`
-----------------------------

I am having more luck with this approach to `DecEq`:

```Haskell
 class SingKind k => DecEqSing k where
      decEqSing :: forall (a :: k) (b :: k) . Sing a -> Sing b -> Dec (Sing a :~: Sing b)

 instance DecEqSing (V2.Nat) where
      decEqSing V2.SZ V2.SZ = Yes Refl
      decEqSing V2.SZ (V2.SS k) = No $ zSIsNotSS' k
      decEqSing (V2.SS k) V2.SZ = No $ zSIsNotSS' k . sym
      decEqSing (V2.SS k1) (V2.SS k2) = let recv = decEqSing k1 k2
                               in case recv of 
                                   Yes prf -> Yes $ congSS' prf
                                   No contra -> No $ contra . revSS'
```

ghci:
```
*Part2.Sec8_3> decEqSing V2.s1 V2.s2
No
*Part2.Sec8_3> decEqSing V2.s1 V2.s1
Yes
```

`MyPair` example
----------------

`DecEq` instance for `MyPair` is harder because I need type level representation of
constituent values.  Possible direction is to define `decEq` as type family as in [idrVsHs_Part2_Sec9_1].
But the following works and is closer to Idris

```Haskell
 -- Note, compilation errors when generating singletons for data MyPair a b = MkMyPair a b 
 -- if I try deriving Eq
 $(singletons [d|
  data MyPair a b = MkMyPair a b deriving (Show)
  |])
```

Note:
```
*Part2.Sec8_3> :t SMkMyPair
SMkMyPair
  :: forall b a (n1 :: a) (n2 :: b).
     Sing n1 -> Sing n2 -> Sing ('MkMyPair n1 n2)
```
And Haskell allows me to express this nicely, the code is almost identical to Idris:

```Haskell
 instance (DecEq (Sing :: a -> Type), DecEq (Sing :: b -> Type)) => DecEq (Sing :: MyPair a b -> Type) where
    decEq (SMkMyPair a1 b1) (SMkMyPair a2 b2) = case decEq a1 a2 of 
         Yes Refl -> case decEq b1 b2 of
             Yes Refl -> Yes Refl
             No contra -> No (secondUnequal Refl contra)
         No contra -> No (firstUnequal contra)

 firstUnequal :: ((Sing a1 :~: Sing a2) -> Void) -> (Sing (MkMyPair a1 b1) :~: Sing (MkMyPair a2 b2)) -> Void
 firstUnequal contra Refl = contra Refl

 secondUnequal :: (Sing a1 :~: Sing a2) -> ((Sing b1 :~: Sing b2) -> Void) ->  (Sing (MkMyPair a1 b1) :~: Sing (MkMyPair a2 b2)) -> Void
 secondUnequal Refl contra Refl = contra Refl
```

This is all very similar to Idris!
Except, in Haskell, I have to work with `ty :: k -> Type` mappings (like `SNat`) instead of directly working with `ty` (`Nat`).

ghci:
```
*Part2.Sec8_3> decEq (SMkMyPair V2.SZ (V2.SS V2.SZ)) (SMkMyPair V2.SZ (V2.SS V2.SZ))
Yes
*Part2.Sec8_3> decEq (SMkMyPair V2.SZ (V2.SS V2.SZ)) (SMkMyPair V2.SZ V2.SZ)
No
```
