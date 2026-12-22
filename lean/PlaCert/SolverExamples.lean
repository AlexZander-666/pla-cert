import PlaCert.Solver
import PlaCert.CheckExamples

/-!
# Smoke evaluation of the computable DP

On the four-sample example `(0,0), (1,2), (2,4), (3,2)` with `ε = 0` the DP
distances are `dp 2 = 1` and `dp 3 = 2` (optimal segment count is `2`).
`#eval` exercises compiled evaluation of the well-founded recursion; kernel
`decide` is not used for rational arithmetic (see `CheckExamples.lean`).
-/

namespace PlaCert

example : StrictMono checkExX := by decide

#eval dp checkExI (by decide) (by simp [checkExI]) ⟨2, by decide⟩
#eval dp checkExI (by decide) (by simp [checkExI]) ⟨3, by decide⟩

end PlaCert
