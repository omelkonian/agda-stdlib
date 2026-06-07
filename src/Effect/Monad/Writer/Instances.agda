------------------------------------------------------------------------
-- The Agda standard library
--
-- Instances for the writer monad
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Monad.Writer.Instances where

open import Algebra using (RawMonoid)
open import Effect.Applicative using (RawApplicative; RawApplicativeZero; RawAlternative)
open import Effect.Choice using (RawChoice)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Monad using (RawMonad; RawMonadZero; RawMonadPlus)
open import Effect.Monad.Writer.Transformer
open import Level using (Level)

private
  variable
    w f : Level
    𝕎 : RawMonoid w f
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

instance
  writerTFunctor : ⦃ RawFunctor M ⦄ → RawFunctor (WriterT 𝕎 M)
  writerTFunctor ⦃ fun ⦄ = functor fun

  writerTEmpty : ⦃ RawEmpty M ⦄ → RawEmpty (WriterT 𝕎 M)
  writerTEmpty ⦃ e ⦄ = empty e

  writerTChoice : ⦃ RawChoice M ⦄ → RawChoice (WriterT 𝕎 M)
  writerTChoice ⦃ ch ⦄ = choice ch

  writerTApplicative : ⦃ RawApplicative M ⦄ → RawApplicative (WriterT 𝕎 M)
  writerTApplicative ⦃ app ⦄ = applicative app

  writerTApplicativeZero : ⦃ RawApplicativeZero M ⦄ → RawApplicativeZero (WriterT 𝕎 M)
  writerTApplicativeZero ⦃ az ⦄ = applicativeZero az

  writerTAlternative : ⦃ RawAlternative M ⦄ → RawAlternative (WriterT 𝕎 M)
  writerTAlternative ⦃ alt ⦄ = alternative alt

  writerTMonad : ⦃ RawMonad M ⦄ → RawMonad (WriterT 𝕎 M)
  writerTMonad ⦃ mon ⦄ = monad mon

  writerTMonadZero : ⦃ RawMonadZero M ⦄ → RawMonadZero (WriterT 𝕎 M)
  writerTMonadZero ⦃ mz ⦄ = monadZero mz

  writerTMonadPlus : ⦃ RawMonadPlus M ⦄ → RawMonadPlus (WriterT 𝕎 M)
  writerTMonadPlus ⦃ mpl ⦄ = monadPlus mpl

  writerTMonadWriter : ⦃ RawMonad M ⦄ → RawMonadWriter 𝕎 (WriterT 𝕎 M)
  writerTMonadWriter ⦃ mon ⦄ = monadWriter mon
