------------------------------------------------------------------------
-- The Agda standard library
--
-- Typeclass instances for List⁺
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.List.NonEmpty.Instances where

open import Data.List.NonEmpty.Effectful
  using (functor; applicative; monad; comonad)
import Data.List.NonEmpty.Effectful.Transformer as Trans
  using (functor; applicative; monad)
open import Data.List.NonEmpty.Effectful.Transformer using (List⁺T)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Monad using (RawMonad)
open import Level using (Level)

private
  variable
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

instance
  -- List⁺ instances
  nonEmptyListFunctor = functor
  nonEmptyListApplicative = applicative
  nonEmptyListMonad = monad
  nonEmptyListComonad = comonad
  -- List⁺T instances
  nonEmptyListTFunctor : ⦃ RawFunctor M ⦄ → RawFunctor (List⁺T M)
  nonEmptyListTFunctor ⦃ fun ⦄ = Trans.functor fun
  nonEmptyListTApplicative : ⦃ RawApplicative M ⦄ → RawApplicative (List⁺T M)
  nonEmptyListTApplicative ⦃ app ⦄ = Trans.applicative app
  nonEmptyListTMonad : ⦃ RawMonad M ⦄ → RawMonad (List⁺T M)
  nonEmptyListTMonad ⦃ mon ⦄ = Trans.monad mon
