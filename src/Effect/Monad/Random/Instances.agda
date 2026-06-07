------------------------------------------------------------------------
-- The Agda standard library
--
-- Typeclass instances for the IO monad
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --guardedness #-}

module Effect.Monad.Random.Instances where

open import Algebra using (RawMonoid)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import IO.Base using (IO)
open import Level using (Level)
open import Effect.Monad.Random
open import Effect.Monad.State.Transformer.Base using (StateT)
open import Effect.Monad.Reader.Transformer.Base using (ReaderT)
open import Effect.Monad.Writer.Transformer.Base using (WriterT)
open import Relation.Binary.Core using (Rel)

private
  variable
    e f g s w : Level
    ℓ↑ : Level↑
    A : Set f
    B : Set g
    E : Set e
    S : Set s
    R : Rel A f
    M : Set↑ ℓ↑
    𝕎 : RawMonoid w g

instance
  ioMonadRandChar = Char.monadRandom
  ioMonadRandRChar = Char.monadRandomR

  ioMonadRandFloat = Float.monadRandom
  ioMonadRandRFloat = Float.monadRandomR

  ioMonadRandℤ = ℤ.monadRandom
  ioMonadRandRℤ = ℤ.monadRandomR

  ioMonadRandℕ = ℕ.monadRandom
  ioMonadRandRℕ = ℕ.monadRandomR

  ioMonadRandWord64 = Word64.monadRandom
  ioMonadRandRWord64 = Word64.monadRandomR

  ioMonadRandFin = λ {n} {{nz}} → Fin.monadRandom n {{nz}}
  ioMonadRandRFin = λ {n} {{nz}} → Fin.monadRandomR n {{nz}}

  ioMonadRandBool = Bool.monadRandom
  ioMonadRandRBool = Bool.monadRandomR

  ioMonadRandList = λ {a} {A} {{rA}} → List.monadRandom {a} {A} (RawMonadRandom.getRandom {M = IO} rA)

  ioMonadRandVec = λ {a} {A} {{rA}} {n} → Vec.monadRandom {a} {A} (RawMonadRandom.getRandom {M = IO} rA) n

  ioMonadRandVec≤ = λ {a} {A} {{rA}} {n} → Vec≤.monadRandom {a} {A} (RawMonadRandom.getRandom {M = IO} rA) n

  ioMonadRandString = String.monadRandom

  ioMonadRandString≤ = λ {n} → String≤.monadRandom n

  ioMonadRandRangedString≤ = λ {a} {b} .{a≤b} {n} → RangedString≤.monadRandom a b a≤b n

  stateTMonadRand : ⦃ RawFunctor M ⦄ → ⦃ RawMonadRandom A M ⦄ → RawMonadRandom A (StateT S M)
  stateTMonadRand ⦃ m ⦄ ⦃ mrand ⦄ = liftStateT m mrand

  stateTMonadRandR : ⦃ RawFunctor M ⦄ → ⦃ RawMonadRandomR A R M ⦄ → RawMonadRandomR A R (StateT S M)
  stateTMonadRandR ⦃ m ⦄ ⦃ mrand ⦄ = liftRStateT m mrand

  readerTMonadRand : ⦃ RawMonadRandom A M ⦄ → RawMonadRandom A (ReaderT B M)
  readerTMonadRand ⦃ mrand ⦄ = liftReaderT mrand

  readerTMonadRandR : ⦃ RawMonadRandomR A R M ⦄ → RawMonadRandomR A R (ReaderT B M)
  readerTMonadRandR ⦃ mrand ⦄ = liftRReaderT mrand

  writerTMonadRand : ⦃ RawFunctor M ⦄ → ⦃ RawMonadRandom A M ⦄ → RawMonadRandom A (WriterT 𝕎 M)
  writerTMonadRand ⦃ m ⦄ ⦃ mrand ⦄ = liftWriterT m mrand

  writerTMonadRandR : ⦃ RawFunctor M ⦄ → ⦃ RawMonadRandomR A R M ⦄ → RawMonadRandomR A R (WriterT 𝕎 M)
  writerTMonadRandR ⦃ m ⦄ ⦃ mrand ⦄ = liftRWriterT m mrand
