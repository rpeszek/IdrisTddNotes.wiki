>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sec8_2z_reverse.idr](../blob/master/src/Part2/Sec8_2z_reverse.idr)  
>_Source lhs program:_ [/src/Part2/Sec8_2z_reverse.lhs](../blob/master/src/Part2/Sec8_2z_reverse.lhs)

Section 8.2 Vect reverse vs Haskell
===================================
This is best read after [Part2_Sec8_2_5_vappd](Part2_Sec8_2_5_vappd).
This note imports `plusZeroRightNeutral`, `plusSuccRightSucc`, `plusCommutative`, 
and `myAppend` from [Part2_Sec8_2_5_vappd](Part2_Sec8_2_5_vappd).

Idris code example
------------------  
```Idris
module Sec8_2z_reverse
import Data.Vect

%default total 

{- 
 proof is needed for typechecker to replace (k + 1) with (S k) - which is by definition (1 + k) 
 plusCommutative 1 k states that 1 + k = k + 1 or (S k) = k + 1
 `rewrite LHS=RHS in ax` rewrites ax replacing RHS with LHS (match on RHS and replace it with LHS)
-}
reverseLemma : Vect (k + 1) elem -> Vect (S k) elem
reverseLemma {k} result = rewrite plusCommutative 1 k in result

myReverse : Vect n elem -> Vect n elem
myReverse [] = []
myReverse (x :: xs) = reverseLemma (myReverse xs ++ [x])

{- 
excercise 1:
Write plusCommutative in terms of
plusZeroRightNeutral : (left : Nat) -> left + 0 = left
plusSuccRightSucc : (left : Nat) -> (right : Nat) -> S (left + right) = left + S right 

Note need to use `rewrite`, simply using  
myPlusCommutes (S k) m = plusSuccRightSucc m k
results in error :

...
Specifically:
        Type mismatch between
                plus m (S k)
        and
                plus m (S k)
-}

myPlusCommutes : (n : Nat) -> (m : Nat) -> n + m = m + n
myPlusCommutes Z m = sym (plusZeroRightNeutral m)
-- myPlusCommutes (S k) m = plusSuccRightSucc m k
myPlusCommutes (S k) m = rewrite myPlusCommutes k m in plusSuccRightSucc m k

{- 
excercise:
Finish the following replacing
reverse' acc [] = ?reverseLemma_nil acc
  reverseLemma_nil : Vect n1 a -> Vect (plus n1 0) a
reverse' acc (x :: xs) = ?reverseLemma_xs (reverse' (x::acc) xs)
  reverseLemma_xs : Vect (S (plus n1 len)) a -> Vect (plus n1 (S len)) a
-}

reverseLemma_nil : Vect n1 a -> Vect (plus n1 0) a
reverseLemma_nil {n1} xs = rewrite plusZeroRightNeutral n1 in xs

reverseLemma_xs :  Vect ((S n1) + len) a -> Vect (plus n1 (S len)) a
reverseLemma_xs {n1} {len} xs = rewrite sym (plusSuccRightSucc n1 len) in xs

-- note, (S n1) + len is defnitionally the same as S (n1 + len)
reverseLemma_test :  Vect ((S n1) + len) a -> Vect (S (n1 + len)) a
reverseLemma_test = id

myReverse2 : Vect n a -> Vect n a
myReverse2 xs = reverse' [] xs
   where reverse' : Vect n a -> Vect m a -> Vect (n+m) a
         reverse' acc [] = reverseLemma_nil acc
         reverse' acc (x :: xs)
                       = reverseLemma_xs (reverse' (x::acc) xs)
```


Compared to Haskell
-------------------
Haskell version is a straightforward copy of Idris code with exception of additional `SNat` parameter
which can be made implicit (or just computed from `Vect n a` - not shown).

```Haskell
{-# LANGUAGE 
    TypeOperators
  , GADTs
  , DataKinds
#-}
{-# OPTIONS_GHC -fwarn-incomplete-patterns #-}
{-# OPTIONS_GHC -fwarn-unused-imports #-}

module Part2.Sec8_2z_reverse where
import Data.CodedByHand (Vect(..), Nat(..), SNat(..), type (+), SNatI, sNat)
import Data.Type.Equality ((:~:)(Refl))
import Part2.Sec8_2_5_vappd (plusZeroRightNeutral, plusSuccRightSucc, plusCommutative, myAppend)

{- slow reverse -}
myReverse :: SNat n -> Vect n elem -> Vect n elem
myReverse _ VNil = VNil
myReverse (SS n) (x ::: xs) = reverseLemma n ((myReverse n xs) `myAppend` (x ::: VNil) )

reverseLemma :: SNat k -> Vect (k + ('S 'Z)) elem -> Vect (S k) elem
reverseLemma k result = case plusCommutative (SS SZ) k of
         Refl -> result

myReverse' :: SNatI n => Vect n a -> Vect n a
myReverse' = myReverse sNat
```

ghci:
```
*Part2.Sec8_2> myReverse (SS (SS (SS SZ))) ("1" ::: "2" ::: "3 "::: VNil)
"3 " ::: ("2" ::: ("1" ::: VNil))
*Part2.Sec8_2> myReverse' ("1" ::: "2" ::: "3 "::: VNil)
"3 " ::: ("2" ::: ("1" ::: VNil))
```

```Haskell
myReverse2 :: SNat n -> Vect n a -> Vect n a
myReverse2 n xs = reverse' SZ n VNil xs
  where reverse' :: SNat n -> SNat m -> Vect n a -> Vect m a -> Vect (n+m) a
        reverse' n _ acc VNil = reverseLemma_nil n acc
        reverse' nacc (SS nxs) acc (x ::: xs)
                      = reverseLemma_xs nacc nxs $ reverse' (SS nacc) nxs (x ::: acc) xs

reverseLemma_nil :: SNat n -> Vect n a -> Vect (n + 'Z) a
reverseLemma_nil n xs = case plusZeroRightNeutral n of
        Refl -> xs

reverseLemma_xs ::  SNat n1 -> SNat len -> Vect ((S n1) + len) a -> Vect (n1 + (S len)) a
reverseLemma_xs n1 len xs = case plusSuccRightSucc n1 len of 
                      Refl -> xs

test = myReverse2 (SS (SS (SS SZ))) ("1" ::: "2" ::: "3 "::: VNil)

{- implicit version, using SNatI n constraint instead of SNat n parameter -}
myReverse2' :: SNatI n => Vect n a -> Vect n a
myReverse2' = myReverse2 sNat

test' = myReverse2' ("1" ::: "2" ::: "3 "::: VNil)
```

Note, there is a runtime cost to these proofs.  It would be cool if there 
was some mechanism to replace these with something like `unsafeCoerce` at runtime.   
This appears to be an issue for Idirs as well:
https://github.com/idris-lang/Idris-dev/issues/3516.  
See also notes for section 10.2.

ghci
```
*Part2.Sec8_2> test
"3 " ::: ("2" ::: ("1" ::: VNil))
*Part2.Sec8_2> test'
"3 " ::: ("2" ::: ("1" ::: VNil))
```
