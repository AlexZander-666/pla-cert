import Mathlib

/-!
# Minimum-segment piecewise-linear approximation: basic definitions

Input instance: sample indices `0, …, n-1` with rational abscissae `x i` and
ordinates `y i`, and a vertical tolerance `ε : ℚ`.

A *feasible segment* `i → j` (`i < j < n`) is the chord through the two sample
points `(x i, y i)` and `(x j, y j)`, required to stay within vertical distance
`ε` of every sample `(x k, y k)` with `i ≤ k ≤ j`.

A *feasible approximation* is a polyline whose vertices are sample indices
`0 = v 0 < v 1 < ⋯ < v m = n - 1` and whose consecutive chords are feasible
segments. Its number of segments is `m`.

This file also defines the directed graph (DAG) on `{0, …, n-1}` whose edges
are the feasible segments, and proves that feasible approximations with `m`
segments and length-`m` paths from `0` to `n-1` in that DAG are the same
objects, via a bijection that preserves the number of segments.
-/

namespace PlaCert

/-- The value at abscissa `x k` of the line through the sample points
`(x i, y i)` and `(x j, y j)`. -/
def interp (x y : ℕ → ℚ) (i j k : ℕ) : ℚ :=
  y i + (y j - y i) * (x k - x i) / (x j - x i)

/-- The segment from sample `i` to sample `j` is feasible for tolerance `ε`:
`i < j < n` and the chord stays within `ε` of every sample between `i` and `j`
(inclusive). Endpoints always attain error `0`. -/
abbrev Feas (x y : ℕ → ℚ) (ε : ℚ) (n : ℕ) (i j : ℕ) : Prop :=
  i < j ∧ j < n ∧ ∀ k ∈ Finset.Icc i j, |interp x y i j k - y k| ≤ ε

/-- The feasible-segment DAG on vertex set `{0, …, n-1}`. -/
abbrev Dag (x y : ℕ → ℚ) (ε : ℚ) (n : ℕ) : ℕ → ℕ → Prop := Feas x y ε n

/-- A feasible piecewise-linear approximation with `m` segments and vertices
drawn from the input samples: a strictly increasing sequence
`v 0 < v 1 < ⋯ < v m` with `v 0 = 0`, `v m = n - 1`, and feasible consecutive
chords. -/
structure Approx (x y : ℕ → ℚ) (ε : ℚ) (n m : ℕ) where
  v : Fin (m + 1) → ℕ
  mono : StrictMono v
  zero : v 0 = 0
  last : v (Fin.last m) = n - 1
  feas : ∀ t : Fin m, Feas x y ε n (v t.castSucc) (v t.succ)

/-- A length-`m` path from `0` to `n - 1` in an abstract directed graph with
edge relation `R`. Note `DagPath` carries no bound on the vertex values beyond
the strict monotonicity and the endpoint conditions. -/
structure DagPath (R : ℕ → ℕ → Prop) (n m : ℕ) where
  v : Fin (m + 1) → ℕ
  mono : StrictMono v
  zero : v 0 = 0
  last : v (Fin.last m) = n - 1
  edge : ∀ t : Fin m, R (v t.castSucc) (v t.succ)

namespace Approx

variable {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ}

/-- Regard a feasible approximation as a path in the feasible-segment DAG. -/
def toDagPath (a : Approx x y ε n m) : DagPath (Dag x y ε n) n m where
  v := a.v
  mono := a.mono
  zero := a.zero
  last := a.last
  edge := a.feas

/-- Regard a path in the feasible-segment DAG as a feasible approximation. -/
def ofDagPath (p : DagPath (Dag x y ε n) n m) : Approx x y ε n m where
  v := p.v
  mono := p.mono
  zero := p.zero
  last := p.last
  feas := p.edge

@[simp] theorem toDagPath_v (a : Approx x y ε n m) :
    a.toDagPath.v = a.v := rfl

@[simp] theorem ofDagPath_v (p : DagPath (Dag x y ε n) n m) :
    (Approx.ofDagPath p).v = p.v := rfl

end Approx

/-- Feasible approximations with `m` segments are in bijection with length-`m`
paths from `0` to `n - 1` in the feasible-segment DAG. The bijection preserves
the number of segments (`m` is the same indexing parameter on both sides). -/
def approxEquivDagPath {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ} :
    Approx x y ε n m ≃ DagPath (Dag x y ε n) n m where
  toFun := Approx.toDagPath
  invFun := Approx.ofDagPath
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

@[simp] theorem approxEquivDagPath_apply {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ}
    (a : Approx x y ε n m) :
    approxEquivDagPath a = a.toDagPath := rfl

@[simp] theorem approxEquivDagPath_symm_apply {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ}
    (p : DagPath (Dag x y ε n) n m) :
    approxEquivDagPath.symm p = Approx.ofDagPath p := rfl

/-- Existence form of the approximation–path correspondence, at fixed segment
count `m`. -/
theorem approx_iff_dagPath {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ} :
    Nonempty (Approx x y ε n m) ↔ Nonempty (DagPath (Dag x y ε n) n m) :=
  ⟨fun ⟨a⟩ => ⟨a.toDagPath⟩, fun ⟨p⟩ => ⟨Approx.ofDagPath p⟩⟩

/-- Existence form, with the segment count existentially quantified. -/
theorem exists_approx_iff_exists_dagPath {x y : ℕ → ℚ} {ε : ℚ} {n : ℕ} :
    (∃ m, Nonempty (Approx x y ε n m)) ↔
      ∃ m, Nonempty (DagPath (Dag x y ε n) n m) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (approx_iff_dagPath (x := x) (y := y) (ε := ε) (n := n) (m := m)).1 hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, (approx_iff_dagPath (x := x) (y := y) (ε := ε) (n := n) (m := m)).2 hm⟩

end PlaCert
