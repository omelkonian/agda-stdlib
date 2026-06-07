------------------------------------------------------------------------
-- The Agda standard library
--
-- Typeclass instances for Maybe
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.Maybe.Instances where

open import Data.Maybe.Effectful
  using (functor; applicative; applicativeZero; alternative
        ; monad; monadZero; monadPlus)
import Data.Maybe.Effectful.Transformer as Trans
  using (functor; applicative; monad)
open import Data.Maybe.Effectful.Transformer using (MaybeT)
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
  -- Maybe
  maybeFunctor = functor
  maybeApplicative = applicative
  maybeApplicativeZero = applicativeZero
  maybeAlternative = alternative
  maybeMonad = monad
  maybeMonadZero = monadZero
  maybeMonadPlus = monadPlus
  -- MaybeT
  maybeTFunctor : ⦃ RawFunctor M ⦄ → RawFunctor (MaybeT M)
  maybeTFunctor ⦃ fun ⦄ = Trans.functor fun
  maybeTApplicative : ⦃ RawApplicative M ⦄ → RawApplicative (MaybeT M)
  maybeTApplicative ⦃ app ⦄ = Trans.applicative app
  maybeTMonad : ⦃ RawMonad M ⦄ → RawMonad (MaybeT M)
  maybeTMonad ⦃ mon ⦄ = Trans.monad mon
