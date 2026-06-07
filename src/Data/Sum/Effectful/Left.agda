------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of the Sum type (Left-biased)
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Level

module Data.Sum.Effectful.Left {a} (A : Set a) (b : Level) where

open import Data.Sum.Base using (map₂ ; inj₁ ; inj₂; _⊎_; [_,_]′)
open import Effect.Choice using (RawChoice)
open import Effect.Core using (Set↑)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative
  using (RawApplicative; RawApplicativeZero; RawAlternative)
open import Effect.Monad using (RawMonad)
open import Function.Base using (const; flip; _∘_; _∘′_; _$_; _|>′_; id)

------------------------------------------------------------------------
-- Left-biased monad instance for _⊎_

Sumₗ : ∀ {ℓ} → Set ℓ → Set (a ⊔ ℓ)
Sumₗ B = A ⊎ B

functor : RawFunctor Sumₗ
functor = record { _<$>_ = map₂ }

applicative : RawApplicative Sumₗ
applicative = record
  { rawFunctor = functor
  ; pure = inj₂
  ; _<*>_ = [ const ∘ inj₁ , map₂ ]′
  }

empty : A → RawEmpty Sumₗ
empty a = record { empty = inj₁ a }

choice : RawChoice Sumₗ
choice = record { _<|>_ = [ flip const , const ∘ inj₂ ]′ }

applicativeZero : A → RawApplicativeZero Sumₗ
applicativeZero a = record
  { rawApplicative = applicative
  ; rawEmpty = empty a
  }

alternative : A → RawAlternative Sumₗ
alternative a = record
  { rawApplicativeZero = applicativeZero a
  ; rawChoice = choice
  }

monad : RawMonad Sumₗ
monad = record
  { rawApplicative = applicative
  ; _>>=_ = [ const ∘′ inj₁ , _|>′_ ]′
  }

join : ∀ {ℓ} {B : Set ℓ} → Sumₗ (Sumₗ B) → Sumₗ B
join = [ inj₁ , id ]′

------------------------------------------------------------------------
-- Get access to other monadic functions

module TraversableA {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {ℓ} {C : Set ℓ} → Sumₗ (F C) → F (Sumₗ C)
  sequenceA (inj₁ a) = pure (inj₁ a)
  sequenceA (inj₂ x) = inj₂ <$> x

  mapA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → (C → F D) → Sumₗ C → F (Sumₗ D)
  mapA f = sequenceA ∘ map₂ f

  forA : ∀ {ℓ ℓ′} {C : Set ℓ} {D : Set ℓ′} → Sumₗ C → (C → F D) → F (Sumₗ D)
  forA = flip mapA

module TraversableM {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  open RawMonad Mon

  open TraversableA rawApplicative public
    renaming
    ( sequenceA to sequenceM
    ; mapA      to mapM
    ; forA      to forM
    )
