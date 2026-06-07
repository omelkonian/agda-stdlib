------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of vectors defined by recursion
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.Vec.Recursive.Effectful where

open import Agda.Builtin.Nat using (suc; zero)
open import Data.Product.Base hiding (map)
open import Data.Vec.Recursive
open import Effect.Core using (Set↑)
open import Effect.Functor
open import Effect.Applicative
open import Effect.Monad
open import Function.Base using (_∘_; flip)

------------------------------------------------------------------------
-- Functor and applicative

functor : ∀ n → RawFunctor (_^ n)
functor n = record { _<$>_ = λ f → map f n }

applicative : ∀ n → RawApplicative (_^ n)
applicative n = record
  { rawFunctor = functor n
  ; pure = replicate n
  ; _<*>_  = ap n
  }

------------------------------------------------------------------------
-- Get access to other monadic functions

module _ {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {a} {A : Set a} {n} → F A ^ n → F (A ^ n)
  sequenceA {n = 0}    _                 = pure _
  sequenceA {n = 1}    fa                = fa
  sequenceA {n = suc (suc _)} (fa , fas) = _,_ <$> fa ⊛ sequenceA fas

  mapA : ∀ {a b} {A : Set a} {B : Set b} {n} → (A → F B) → A ^ n → F (B ^ n)
  mapA f = sequenceA ∘ map f _

  forA : ∀ {a b} {A : Set a} {B : Set b} {n} → A ^ n → (A → F B) → F (B ^ n)
  forA = flip mapA

module _ {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  private App = RawMonad.rawApplicative Mon

  sequenceM : ∀ {a} {A : Set a} {n} → M A ^ n → M (A ^ n)
  sequenceM = sequenceA App

  mapM : ∀ {a b} {A : Set a} {B : Set b} {n} → (A → M B) → A ^ n → M (B ^ n)
  mapM = mapA App

  forM : ∀ {a b} {A : Set a} {B : Set b} {n} → A ^ n → (A → M B) → M (B ^ n)
  forM = forA App
