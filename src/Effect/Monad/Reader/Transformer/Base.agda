------------------------------------------------------------------------
-- The Agda standard library
--
-- Basic type and definition of the reader monad transformer
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Monad.Reader.Transformer.Base {r} (R : Set r) where

open import Effect.Core using (Level↑; Set↑)
open import Level using (Level; Setω; suc; _⊔_)
open import Function.Base using (id)

private
  variable
    a : Level
    ℓ↑ : Level↑
    A : Set a
    M : Set↑ ℓ↑

------------------------------------------------------------------------
-- Reader monad operations

record RawMonadReader
       (M : Set↑ ℓ↑)
       : Setω where
  field
    reader : (R → A) → M A
    local  : (R → R) → M A → M A

  ask : M R
  ask = reader id

------------------------------------------------------------------------
-- Reader monad transformer

record ReaderT
       (M : Set↑ ℓ↑)
       {a : Level}
       (A : Set a)
       : Set (r ⊔ ℓ↑ a) where
  constructor mkReaderT
  field runReaderT : R → M A
open ReaderT public
