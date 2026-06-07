------------------------------------------------------------------------
-- The Agda standard library
--
-- Left-biased universe-sensitive functor and monad instances for the
-- Product type.
--
-- To minimize the universe level of the RawFunctor, we require that
-- elements of B are "lifted" to a copy of B at a higher universe level
-- (a ⊔ b). See the Data.Product.Effectful.Examples for how this is
-- done.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Algebra
open import Level

module Data.Product.Effectful.Left
  {a e} (A : RawMonoid a e) (b : Level) where

open import Data.Product.Base using (_,_; map₁; map₂; zip; uncurry)
import Data.Product.Effectful.Left.Base as Base using (Productₗ; functor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Core using (Set↑)
open import Effect.Monad using (RawMonad; RawMonadT; mkRawMonad)
open import Function.Base using (id; flip; _∘_; _∘′_)

open RawMonoid A

------------------------------------------------------------------------
-- Re-export the base contents publically

open Base Carrier b public

------------------------------------------------------------------------
-- Basic records

applicative : RawApplicative Productₗ
applicative = record
  { rawFunctor = functor
  ; pure = ε ,_
  ; _<*>_  = zip _∙_ id
  }

monad : RawMonad Productₗ
monad = record
  { rawApplicative = applicative
  ; _>>=_ = uncurry λ w₁ a f → map₁ (w₁ ∙_) (f a)
  }

-- The monad instance also requires some mucking about with universe levels.
monadT : RawMonadT (λ ℓ↑ₘ → ℓ↑ₘ ∘ (a ⊔_)) (λ M → M ∘′ Productₗ)
monadT MM = record
  { lift = (ε ,_) <$>_
  ; rawMonad = mkRawMonad _
                 (pure ∘′ (ε ,_))
                 (λ ma f → ma >>= uncurry λ w x → map₁ (w ∙_) <$> f x)
  } where open RawMonad MM

------------------------------------------------------------------------
-- Get access to other monadic functions

module TraversableA {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {ℓ} {C : Set ℓ} → Productₗ (F C) → F (Productₗ C)
  sequenceA (x , fa) = (x ,_) <$> fa

  mapA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → F D) → Productₗ C → F (Productₗ D)
  mapA f = sequenceA ∘ map₂ f

  forA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Productₗ C → (C → F D) → F (Productₗ D)
  forA = flip mapA

module TraversableM {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  open RawMonad Mon

  open TraversableA rawApplicative public
    renaming
    ( sequenceA to sequenceM
    ; mapA      to mapM
    ; forA      to forM
    )
