------------------------------------------------------------------------
-- The Agda standard library
--
-- Typeclass instances for the IO monad
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --guardedness #-}

module Effect.Monad.IO.Instances where

open import Algebra using (RawMonoid)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import Effect.Monad.IO
open import Effect.Monad.State.Transformer.Base using (StateT)
open import Effect.Monad.Reader.Transformer.Base using (ReaderT)
open import Effect.Monad.Writer.Transformer.Base using (WriterT)
open import Level using (Level)

private
  variable
    s r w f : Level
    S : Set s
    R : Set r
    ℓ↑ : Level↑
    M : Set↑ ℓ↑
    𝕎 : RawMonoid w f

instance
  ioMonadIO = monadIO

  stateTMonadIO : ⦃ RawFunctor M ⦄ → ⦃ RawMonadIO M ⦄ → RawMonadIO (StateT S M)
  stateTMonadIO ⦃ m ⦄ ⦃ mio ⦄ = liftStateT m mio

  readerTMonadIO : ⦃ RawMonadIO M ⦄ → RawMonadIO (ReaderT R M)
  readerTMonadIO ⦃ mio ⦄ = liftReaderT mio

  writerTMonadIO : ⦃ RawFunctor M ⦄ → ⦃ RawMonadIO M ⦄ → RawMonadIO (WriterT 𝕎 M)
  writerTMonadIO ⦃ m ⦄ ⦃ mio ⦄ = liftWriterT m mio
