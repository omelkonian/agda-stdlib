------------------------------------------------------------------------
-- The Agda standard library
--
-- Basic type and definition of the writer monad transformer
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Monad.Writer.Transformer.Base where

open import Algebra using (RawMonoid)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import Function.Base using (id; _∘′_)
open import Level using (Level; Setω; suc; _⊔_)

private
  variable
    w f a : Level
    ℓ↑ : Level↑
    A : Set a
    M : Set↑ ℓ↑
    𝕎 : RawMonoid w f

------------------------------------------------------------------------
-- Writer monad operations

record RawMonadWriter
       (𝕎 : RawMonoid w f)
       (M : Set↑ ℓ↑)
       : Setω where
  open RawMonoid 𝕎 renaming (Carrier to W)
  field
    writer : W × A → M A
    listen : M A → M (W × A)
    pass   : M ((W → W) × A) → M A

  tell : W → M (⊤ {f})
  tell w = writer (w , tt)

------------------------------------------------------------------------
-- Writer monad transformer (CPS-encoded)

record WriterT
       (𝕎 : RawMonoid w f)
       (M : Set↑ ℓ↑)
       {a : Level}
       (A : Set a)
       : Set (w ⊔ ℓ↑ (w ⊔ a)) where
  constructor mkWriterT
  open RawMonoid 𝕎 renaming (Carrier to W)
  field runWriterT : W → M (W × A)
open WriterT public

module _ {𝕎 : RawMonoid w f} where

  open RawMonoid 𝕎 renaming (Carrier to W)

  evalWriterT : RawFunctor M → WriterT 𝕎 M A → M A
  evalWriterT M ma = proj₂ <$> runWriterT ma ε
    where open RawFunctor M

  execWriterT : RawFunctor M → WriterT 𝕎 M A → M W
  execWriterT M ma = proj₁ <$> runWriterT ma ε
    where open RawFunctor M
