------------------------------------------------------------------------
-- The Agda standard library
--
-- Instances for the reader monad
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Monad.Reader.Instances where

open import Effect.Choice using (RawChoice)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative; RawApplicativeZero; RawAlternative)
open import Effect.Monad using (RawMonad; RawMonadZero; RawMonadPlus)
open import Effect.Monad.Reader.Transformer
open import Level using (Level)

private
  variable
    r : Level
    R R₁ R₂ : Set r
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

instance
  readerTFunctor : ⦃ RawFunctor M ⦄ → RawFunctor (ReaderT R M)
  readerTFunctor ⦃ fun ⦄ = functor fun

  readerTApplicative : ⦃ RawApplicative M ⦄ → RawApplicative (ReaderT R M)
  readerTApplicative ⦃ app ⦄ = applicative app

  readerTEmpty : ⦃ RawEmpty M ⦄ → RawEmpty (ReaderT R M)
  readerTEmpty ⦃ e ⦄ = empty e

  readerTChoice : ⦃ RawChoice M ⦄ → RawChoice (ReaderT R M)
  readerTChoice ⦃ ch ⦄ = choice ch

  readerTApplicativeZero : ⦃ RawApplicativeZero M ⦄ → RawApplicativeZero (ReaderT R M)
  readerTApplicativeZero ⦃ az ⦄ = applicativeZero az

  readerTAlternative : ⦃ RawAlternative M ⦄ → RawAlternative (ReaderT R M)
  readerTAlternative ⦃ alt ⦄ = alternative alt

  readerTMonad : ⦃ RawMonad M ⦄ → RawMonad (ReaderT R M)
  readerTMonad ⦃ mon ⦄ = monad mon

  readerTMonadZero : ⦃ RawMonadZero M ⦄ → RawMonadZero (ReaderT R M)
  readerTMonadZero ⦃ mz ⦄ = monadZero mz

  readerTMonadPlus : ⦃ RawMonadPlus M ⦄ → RawMonadPlus (ReaderT R M)
  readerTMonadPlus ⦃ mpl ⦄ = monadPlus mpl

  readerTMonadReader : ⦃ RawMonad M ⦄ → RawMonadReader R (ReaderT R M)
  readerTMonadReader ⦃ mon ⦄ = monadReader mon
