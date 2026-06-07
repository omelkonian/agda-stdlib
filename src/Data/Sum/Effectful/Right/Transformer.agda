------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of the Sum type (Right-biased)
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

open import Level

module Data.Sum.Effectful.Right.Transformer (a : Level) {b} (B : Set b) where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map₁; [_,_]′)
open import Effect.Choice using (RawChoice)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative
  using (RawApplicative; RawApplicativeZero; RawAlternative)
open import Effect.Monad using (RawMonad; RawMonadTd)
open import Function.Base using (const; flip; _∘_; _∘′_; _$_)

open import Data.Sum.Effectful.Right a B using (Sumᵣ)

private
  variable
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

------------------------------------------------------------------------
-- Right-biased monad transformer instance for _⊎_

record SumᵣT
         (M : Set↑ ℓ↑)
         {ℓ : Level}
         (C : Set ℓ) : Set (ℓ↑ (b ⊔ ℓ)) where
  constructor mkSumᵣT
  field runSumᵣT : M (Sumᵣ C)
open SumᵣT public

------------------------------------------------------------------------
-- Structure

functor : RawFunctor M → RawFunctor (SumᵣT M)
functor M = record
  { _<$>_ = λ f → mkSumᵣT ∘′ (map₁ f <$>_) ∘′ runSumᵣT
  } where open RawFunctor M

applicative : RawApplicative M → RawApplicative (SumᵣT M)
applicative M = record
  { rawFunctor = functor rawFunctor
  ; pure = mkSumᵣT ∘′ pure ∘′ inj₁
  ; _<*>_ = λ mf mx → mkSumᵣT ([ map₁ , const ∘′ inj₂ ]′ <$> runSumᵣT mf <*> runSumᵣT mx)
  } where open RawApplicative M

empty : RawApplicative M → B → RawEmpty (SumᵣT M)
empty M b₀ = record
  { empty = mkSumᵣT (pure (inj₂ b₀))
  } where open RawApplicative M

choice : RawApplicative M → RawChoice (SumᵣT M)
choice M = record
  { _<|>_ = λ ma₁ ma₂ → mkSumᵣT ([ const ∘ inj₁ , flip const ]′ <$> runSumᵣT ma₁ <*> runSumᵣT ma₂)
  } where open RawApplicative M

applicativeZero : RawApplicative M → B → RawApplicativeZero (SumᵣT M)
applicativeZero M b₀ = record
  { rawApplicative = applicative M
  ; rawEmpty = empty M b₀
  }

alternative : RawApplicative M → B → RawAlternative (SumᵣT M)
alternative M b₀ = record
  { rawApplicativeZero = applicativeZero M b₀
  ; rawChoice = choice M
  }

monad : RawMonad M → RawMonad (SumᵣT M)
monad M = record
  { rawApplicative = applicative rawApplicative
  ; _>>=_ = λ ma f → mkSumᵣT $ do
                       a ← runSumᵣT ma
                       [ runSumᵣT ∘′ f , pure ∘′ inj₂ ]′ a
  } where open RawMonad M

monadTd : ∀ {ℓ↑ₘ} {M : Set↑ ℓ↑ₘ} → RawMonad M → RawMonadTd M (SumᵣT M)
monadTd M = record
  { lift = mkSumᵣT ∘′ (inj₁ <$>_)
  ; rawMonad = monad M
  } where open RawMonad M
