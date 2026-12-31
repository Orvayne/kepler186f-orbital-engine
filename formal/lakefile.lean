import Lake
open Lake DSL

package «kepler186f_formal»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.37.1"

@[default_target]
lean_lib Kepler186f
