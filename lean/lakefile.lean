import Lake
open Lake DSL

package «ringlookup» where

@[default_target]
lean_lib «RingLookup» where
  -- core-library-only formalization (no Mathlib dependency)
