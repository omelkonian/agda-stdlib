------------------------------------------------------------------------
-- The Agda standard library
--
-- Right-biased universe-sensitive functor and monad instances for the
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

module Data.Product.Effectful.Right
  (a : Level) {b e} (B : RawMonoid b e) where

open import Data.Product.Base using (_,_; map₁; map₂; zip; uncurry)
import Data.Product.Effectful.Right.Base as Base using (Productᵣ; functor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Core using (Set↑)
open import Effect.Monad using (RawMonad; RawMonadT; mkRawMonad)
open import Function.Base using (id; flip; _∘_; _∘′_)

open RawMonoid B

------------------------------------------------------------------------
-- Re-export the base contents publically

open Base Carrier a public

------------------------------------------------------------------------
-- Basic records

applicative : RawApplicative Productᵣ
applicative = record
  { rawFunctor = functor
  ; pure = _, ε
  ; _<*>_  = zip id _∙_
  }

monad : RawMonad Productᵣ
monad = record
  { rawApplicative = applicative
  ; _>>=_ = uncurry λ a w₁ f → map₂ (w₁ ∙_) (f a)
  }

monadT : RawMonadT (λ ℓ↑ₘ → ℓ↑ₘ ∘ (b ⊔_)) (λ M → M ∘′ Productᵣ)
monadT MM = record
  { lift = (_, ε) <$>_
  ; rawMonad = mkRawMonad _
                 (pure ∘′ (_, ε))
                 (λ ma f → ma >>= uncurry λ x w → map₂ (w ∙_) <$> f x)
  } where open RawMonad MM

------------------------------------------------------------------------
-- Get access to other monadic functions

module TraversableA {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {ℓ} {C : Set ℓ} → Productᵣ (F C) → F (Productᵣ C)
  sequenceA (fa , y) = (_, y) <$> fa

  mapA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → F D) → Productᵣ C → F (Productᵣ D)
  mapA f = sequenceA ∘ map₁ f

  forA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Productᵣ C → (C → F D) → F (Productᵣ D)
  forA = flip mapA

module TraversableM {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  open RawMonad Mon

  open TraversableA rawApplicative public
    renaming
    ( sequenceA to sequenceM
    ; mapA      to mapM
    ; forA      to forM
    )
