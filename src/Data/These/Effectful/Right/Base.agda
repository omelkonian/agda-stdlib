------------------------------------------------------------------------
-- The Agda standard library
--
-- Base definitions for the right-biased universe-sensitive functor and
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

module Data.These.Effectful.Right.Base (a : Level) {b} (B : Set b) where

open import Data.These.Base using (These; this; that; these; map₁)
open import Effect.Core using (Set↑)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Monad using (RawMonad)
open import Function.Base using (flip; _∘_)
open import Level using (Level)

private
  variable
    ℓ ℓ′ : Level

Theseᵣ : ∀ {ℓ} → Set ℓ → Set (b ⊔ ℓ)
Theseᵣ A = These A B

functor : RawFunctor Theseᵣ
functor = record { _<$>_ = map₁ }

------------------------------------------------------------------------
-- Get access to other monadic functions

module _ {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {ℓ} {C : Set ℓ} → Theseᵣ (F C) → F (Theseᵣ C)
  sequenceA (this a)    = this <$> a
  sequenceA (that b)    = pure (that b)
  sequenceA (these a b) = flip these b <$> a

  mapA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → F D) → Theseᵣ C → F (Theseᵣ D)
  mapA f = sequenceA ∘ map₁ f

  forA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Theseᵣ C → (C → F D) → F (Theseᵣ D)
  forA = flip mapA

module _ {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  private App = RawMonad.rawApplicative Mon

  sequenceM : ∀ {ℓ} {C : Set ℓ} → Theseᵣ (M C) → M (Theseᵣ C)
  sequenceM = sequenceA App

  mapM : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → M D) → Theseᵣ C → M (Theseᵣ D)
  mapM = mapA App

  forM : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Theseᵣ C → (C → M D) → M (Theseᵣ D)
  forM = forA App
