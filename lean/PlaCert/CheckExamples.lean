import PlaCert.Check

/-!
# Smoke tests for the computable checker

The four-sample instance `(0,0), (1,2), (2,4), (3,2)` with `ε = 0` has optimum
two segments (`0 → 2 → 3`); the checker accepts the matching certificate and
rejects a one-segment certificate `0 → 3`.
-/

namespace PlaCert

def checkExX : Fin 4 → ℚ := ![(0 : ℚ), 1, 2, 3]
def checkExY : Fin 4 → ℚ := ![(0 : ℚ), 2, 4, 2]
def checkExI : Instance 4 := ⟨checkExX, checkExY, 0⟩

/-- Vertices `[0, 2, 3]` as `Fin 4` values. -/
def checkExV : Fin 3 → Fin 4 :=
  ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

def checkExD : Fin 4 → ℤ := ![0, 1, 1, 2]

def checkExC : Cert 4 := ⟨2, checkExV, checkExD⟩

/-- A one-segment certificate `0 → 3` (the chord misses sample 1). -/
def checkBadV : Fin 2 → Fin 4 := ![⟨0, by decide⟩, ⟨3, by decide⟩]
def checkBadD : Fin 4 → ℤ := ![0, 1, 1, 1]
def checkBadC : Cert 4 := ⟨1, checkBadV, checkBadD⟩

#eval checkCert checkExI checkExC
#eval checkCert checkExI checkBadC

end PlaCert
