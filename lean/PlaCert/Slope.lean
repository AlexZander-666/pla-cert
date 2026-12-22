import PlaCert.Basic

/-!
# Slope-interval characterization of feasible segments

The executable tooling (the O(n^2) solver and the independent checker) does not
evaluate every chord at every intermediate sample.  It uses the following
algebraic characterization instead: for a fixed left endpoint `i`, the chord
`i → j` has slope `s = (y j - y i)/(x j - x i)` and is feasible iff `s` lies
in the interval `[slopeLo i k, slopeHi i k]` for every sample `k` with
`i < k ≤ j`, where

    slopeLo i k = (y k - y i - ε)/(x k - x i),
    slopeHi i k = (y k - y i + ε)/(x k - x i).

`feas_iff_slope_bounds` proves this equivalence in Lean, so the fast
enumeration used by the scripts is backed by a machine-checked theorem and not
only by randomized cross-checks against the definition.
-/

namespace PlaCert

/-- Exact slope of the chord from sample `i` to sample `j`. -/
def slope (x y : ℕ → ℚ) (i j : ℕ) : ℚ := (y j - y i) / (x j - x i)

/-- Lower slope bound contributed by sample `k`, viewed from `i`. -/
def slopeLo (x y : ℕ → ℚ) (ε : ℚ) (i k : ℕ) : ℚ := (y k - y i - ε) / (x k - x i)

/-- Upper slope bound contributed by sample `k`, viewed from `i`. -/
def slopeHi (x y : ℕ → ℚ) (ε : ℚ) (i k : ℕ) : ℚ := (y k - y i + ε) / (x k - x i)

/-- Pointwise algebra: the chord through `(xi, yi)` and `(xj, yj)` is within
`ε` of `(xk, yk)` iff the chord slope lies between the two bounds from `k`.
The hypotheses say `xi < xj` and `xi < xk`, so both denominators are positive. -/
theorem abs_interp_sub_le_iff {xi yi xj yj xk yk ε : ℚ} (hij : xi < xj) (hik : xi < xk) :
    |yi + (yj - yi) * (xk - xi) / (xj - xi) - yk| ≤ ε ↔
      (yk - yi - ε) / (xk - xi) ≤ (yj - yi) / (xj - xi) ∧
        (yj - yi) / (xj - xi) ≤ (yk - yi + ε) / (xk - xi) := by
  have hD : 0 < xj - xi := sub_pos.mpr hij
  have hd : 0 < xk - xi := sub_pos.mpr hik
  have hident : yi + (yj - yi) * (xk - xi) / (xj - xi) - yk =
      ((yj - yi) / (xj - xi)) * (xk - xi) + (yi - yk) := by
    field_simp
    ring
  rw [hident, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hd]
      linarith
    · rw [le_div_iff₀ hd]
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hd] at h1
      linarith
    · rw [le_div_iff₀ hd] at h2
      linarith

/-- **Slope-interval characterization.** Under strictly increasing abscissae to
the right of `i` (for indices up to `j`), the segment `i → j` is feasible iff
its slope lies in every bound interval contributed by the samples
`i < k ≤ j`.  This is the invariant maintained by the incremental O(n^2)
feasibility scan in `scripts/pla_solver.py` and `scripts/check_certificate.py`. -/
theorem feas_iff_slope_bounds {x y : ℕ → ℚ} {ε : ℚ} {n i j : ℕ}
    (hij : i < j) (hj : j < n) (hε : 0 ≤ ε)
    (hx : ∀ k, i < k → k ≤ j → x i < x k) :
    Feas x y ε n i j ↔
      ∀ k ∈ Finset.Ioc i j,
        slopeLo x y ε i k ≤ slope x y i j ∧ slope x y i j ≤ slopeHi x y ε i k := by
  constructor
  · intro h k hk
    rw [Finset.mem_Ioc] at hk
    obtain ⟨hik, hkj⟩ := hk
    have hk' : |interp x y i j k - y k| ≤ ε := by
      have := h.2.2 k (by rw [Finset.mem_Icc]; omega)
      simpa [interp] using this
    have hxij : x i < x j := hx j hij le_rfl
    have hxik : x i < x k := hx k hik hkj
    have := (abs_interp_sub_le_iff (xi := x i) (yi := y i) (xj := x j) (yj := y j)
      (xk := x k) (yk := y k) (ε := ε) hxij hxik).1 (by simpa [interp] using hk')
    simpa [slope, slopeLo, slopeHi] using this
  · intro h
    refine ⟨hij, hj, ?_⟩
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨hik, hkj⟩ := hk
    by_cases hki : k = i
    · -- k = i: chord value equals y i
      rw [hki]
      have : interp x y i j i = y i := by
        simp [interp]
      rw [this, sub_self, abs_zero]
      exact hε
    · have hik' : i < k := lt_of_le_of_ne hik (Ne.symm hki)
      by_cases hkj_eq : k = j
      · -- k = j: chord value equals y j
        rw [hkj_eq]
        have hne : x j - x i ≠ 0 := ne_of_gt (sub_pos.mpr (hx j hij le_rfl))
        have hval : interp x y i j j = y j := by
          rw [interp, mul_div_cancel_right₀ _ hne]
          ring
        rw [hval, sub_self, abs_zero]
        exact hε
      · -- i < k < j: use the slope bounds
        have hkj' : k < j := lt_of_le_of_ne hkj hkj_eq
        have hkIoc : k ∈ Finset.Ioc i j := by
          rw [Finset.mem_Ioc]
          exact ⟨hik', le_of_lt hkj'⟩
        have hb := h k hkIoc
        have hxij : x i < x j := hx j hij le_rfl
        have hxik : x i < x k := hx k hik' (le_of_lt hkj')
        have := (abs_interp_sub_le_iff (xi := x i) (yi := y i) (xj := x j) (yj := y j)
          (xk := x k) (yk := y k) (ε := ε) hxij hxik).2 (by
            simpa [slope, slopeLo, slopeHi] using hb)
        simpa [interp] using this

/-- The same characterization phrased with the running maximum of the lower
bounds and the running minimum of the upper bounds, which is what the
incremental scan in the scripts stores (`lo`/`hi`). -/
theorem feas_iff_sup'_inf' {x y : ℕ → ℚ} {ε : ℚ} {n i j : ℕ}
    (hij : i < j) (hj : j < n) (hε : 0 ≤ ε)
    (hx : ∀ k, i < k → k ≤ j → x i < x k)
    (hne : (Finset.Ioc i j).Nonempty) :
    Feas x y ε n i j ↔
      (Finset.Ioc i j).sup' hne (fun k => slopeLo x y ε i k) ≤ slope x y i j ∧
        slope x y i j ≤ (Finset.Ioc i j).inf' hne (fun k => slopeHi x y ε i k) := by
  rw [feas_iff_slope_bounds hij hj hε hx]
  constructor
  · intro h
    exact ⟨(Finset.sup'_le_iff hne (fun k => slopeLo x y ε i k)).2
        (fun k hk => (h k hk).1),
      (Finset.le_inf'_iff hne (fun k => slopeHi x y ε i k)).2
        (fun k hk => (h k hk).2)⟩
  · rintro ⟨h1, h2⟩ k hk
    exact ⟨(Finset.sup'_le_iff hne (fun k => slopeLo x y ε i k)).1 h1 k hk,
      (Finset.le_inf'_iff hne (fun k => slopeHi x y ε i k)).1 h2 k hk⟩

end PlaCert
