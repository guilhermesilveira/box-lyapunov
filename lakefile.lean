import Lake
open Lake DSL

package "box-lyapunov" where
  version := v!"0.1.0"
  keywords := #["math", "dynamical-systems", "lyapunov", "stability", "mean-value-theorem"]

require "leanprover-community" / "mathlib"

@[default_target]
lean_lib «BoxLyapunov» where
