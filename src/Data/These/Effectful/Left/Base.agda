------------------------------------------------------------------------
-- The Agda standard library
--
-- Base definitions for the left-biased universe-sensitive functor and
-- monad instances for These.
--
-- To minimize the universe level of the RawFunctor, we require that
-- elements of B are "lifted" to a copy of B at a higher universe level
-- (a ⊔ b).
-- See the Data.Product.Effectful.Examples for how this is done in a
-- Product-based similar setting.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Level

module Data.These.Effectful.Left.Base {a} (A : Set a) (b : Level) where

open import Data.These.Base using (These; this; that; these; map₂)
open import Effect.Core using (Set↑)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Monad using (RawMonad)
open import Function.Base using (_∘_; flip)
open import Level using (Level)

private
  variable
    ℓ ℓ′ : Level

Theseₗ : ∀ {ℓ} → Set ℓ → Set (a ⊔ ℓ)
Theseₗ B = These A B

functor : RawFunctor Theseₗ
functor = record { _<$>_ = map₂ }

------------------------------------------------------------------------
-- Get access to other monadic functions

module _ {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {ℓ} {C : Set ℓ} → Theseₗ (F C) → F (Theseₗ C)
  sequenceA (this a)    = pure (this a)
  sequenceA (that b)    = that <$> b
  sequenceA (these a b) = these a <$> b

  mapA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → F D) → Theseₗ C → F (Theseₗ D)
  mapA f = sequenceA ∘ map₂ f

  forA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Theseₗ C → (C → F D) → F (Theseₗ D)
  forA = flip mapA

module _ {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  private App = RawMonad.rawApplicative Mon

  sequenceM : ∀ {ℓ} {C : Set ℓ} → Theseₗ (M C) → M (Theseₗ C)
  sequenceM = sequenceA App

  mapM : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → M D) → Theseₗ C → M (Theseₗ D)
  mapM = mapA App

  forM : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Theseₗ C → (C → M D) → M (Theseₗ D)
  forM = forA App
