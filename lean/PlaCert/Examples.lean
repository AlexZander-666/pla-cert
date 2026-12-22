import PlaCert.Complete

/-!
# Worked example: a four-sample instance with optimum two segments

Samples `(0, 0), (1, 2), (2, 4), (3, 2)`, tolerance `ε = 0`.

* The chord `0 → 2` passes through `(1, 2)` exactly, and `2 → 3` has no
  interior samples, so the vertices `[0, 2, 3]` give a feasible `2`-segment
  approximation.
* The labels `d = (0, 1, 1, 2)` satisfy the certificate condition; the only
  feasible edge from `0` to `3` does not exist (the chord misses `(1, 2)` by
  `4/3`), so the potential is `≤ 2` at sample `3`.
* Hence `2` is optimal by `PlaCert.isOpt_of_isCertificate`.

The feasibility and certificate arithmetic is checked by `norm_num`; the
`Fin`-indexed side conditions are checked by kernel reduction (`decide`).
-/

namespace PlaCert

/-- Abscissae `0, 1, 2, 3, …`. -/
def exX : ℕ → ℚ := fun i => (i : ℚ)

/-- Samples `y 0 = 0`, `y 1 = 2`, `y 2 = 4`, `y 3 = 2`, and `0` afterwards. -/
def exY : ℕ → ℚ := fun i =>
  if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 2 else 0

/-- Candidate labels `d = (0, 1, 1, 2)`, and `0` afterwards. -/
def exD : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 2 else 0

/-- The chord `0 → 2` stays within `0` of every sample between `0` and `2`. -/
theorem ex_feas_02 : Feas exX exY 0 4 0 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk0, hk2⟩ := hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> norm_num [interp, exX, exY]

/-- The adjacent segment `2 → 3` is feasible. -/
theorem ex_feas_23 : Feas exX exY 0 4 2 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hk3⟩ := hk
  have hk' : k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl <;> norm_num [interp, exX, exY]

/-- The single chord `0 → 3` is infeasible: at sample `1` its value is
`2/3` while `y 1 = 2`. -/
theorem ex_not_feas_03 : ¬ Feas exX exY 0 4 0 3 := by
  intro h
  have h1 := h.2.2 1 (by rw [Finset.mem_Icc]; norm_num)
  norm_num [interp, exX, exY] at h1

/-- The chord `1 → 3` is infeasible: at sample `2` its value is `2` while
`y 2 = 4`. -/
theorem ex_not_feas_13 : ¬ Feas exX exY 0 4 1 3 := by
  intro h
  have h1 := h.2.2 2 (by rw [Finset.mem_Icc]; norm_num)
  norm_num [interp, exX, exY] at h1

theorem ex_cert : IsCertificate exX exY 0 4 exD := by
  refine ⟨by norm_num [exD], ?_⟩
  intro i j hij
  have hi : i < 4 := lt_trans hij.1 hij.2.1
  have hj : j < 4 := hij.2.1
  interval_cases i <;> interval_cases j <;> norm_num [exD]
  all_goals
    exfalso
    exact absurd hij ex_not_feas_03

/-- The vertices `[0, 2, 3]`. -/
def exV : Fin 3 → ℕ := ![0, 2, 3]

theorem ex_approx : Nonempty (Approx exX exY 0 4 2) := by
  refine ⟨⟨exV, ?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · intro t
    fin_cases t
    · simpa [exV] using ex_feas_02
    · simpa [exV] using ex_feas_23

/-- The four-sample example has minimum segment count `2`, proved via the
certificate. -/
theorem ex_isOpt : IsOpt exX exY 0 4 2 :=
  isOpt_of_isCertificate ex_cert (by decide) ex_approx

end PlaCert
