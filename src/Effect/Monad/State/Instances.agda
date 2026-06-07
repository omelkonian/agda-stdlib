------------------------------------------------------------------------
-- The Agda standard library
--
-- Instances for the state monad
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Monad.State.Instances where

open import Algebra using (RawMonoid)
open import Effect.Choice using (RawChoice)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative; RawApplicativeZero; RawAlternative)
open import Effect.Monad using (RawMonad; RawMonadZero; RawMonadPlus)
open import Effect.Monad.State.Transformer
open import Level using (Level)

private
  variable
    s : Level
    S S₁ : Set s
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

instance
  stateTFunctor : ⦃ RawFunctor M ⦄ → RawFunctor (StateT S M)
  stateTFunctor ⦃ fun ⦄ = functor fun

  stateTApplicative : ⦃ RawMonad M ⦄ → RawApplicative (StateT S M)
  stateTApplicative ⦃ mon ⦄ = applicative mon

  stateTEmpty : ⦃ RawEmpty M ⦄ → RawEmpty (StateT S M)
  stateTEmpty ⦃ e ⦄ = empty e

  stateTChoice : ⦃ RawChoice M ⦄ → RawChoice (StateT S M)
  stateTChoice ⦃ ch ⦄ = choice ch

  stateTApplicativeZero : ⦃ RawMonadZero M ⦄ → RawApplicativeZero (StateT S M)
  stateTApplicativeZero ⦃ mz ⦄ = applicativeZero mz

  stateTAlternative : ⦃ RawMonadPlus M ⦄ → RawAlternative (StateT S M)
  stateTAlternative ⦃ mpl ⦄ = alternative mpl

  stateTMonad : ⦃ RawMonad M ⦄ → RawMonad (StateT S M)
  stateTMonad ⦃ mon ⦄ = monad mon

  stateTMonadZero : ⦃ RawMonadZero M ⦄ → RawMonadZero (StateT S M)
  stateTMonadZero ⦃ mz ⦄ = monadZero mz

  stateTMonadPlus : ⦃ RawMonadPlus M ⦄ → RawMonadPlus (StateT S M)
  stateTMonadPlus ⦃ mpl ⦄ = monadPlus mpl

  stateTMonadState : ⦃ RawMonad M ⦄ → RawMonadState S (StateT S M)
  stateTMonadState ⦃ mon ⦄ = monadState mon
