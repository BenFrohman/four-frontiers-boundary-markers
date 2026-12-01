/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lake

/-!
# lakefile

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

open Lake DSL

package «four-frontiers-boundary-markers» where
  version := v!"0.1.0"

@[default_target]
lean_lib Fourfrontiers where
  globs := #[.one `Fourfrontiers, .one `FrontiersArchitecture, .submodules `Fourfrontiers]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.22.0"
