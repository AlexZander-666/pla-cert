import PlaCert.Complete

/-!
# A greedy strategy fails: the farthest feasible first segment can be wrong

Instance: five samples `(0,0), (1,1), (2,2), (3,0), (4,1)` with tolerance
`ε = 1`.

The feasible segments are

    0 → 1, 0 → 2, 1 → 2, 1 → 4, 2 → 3, 3 → 4.

The farthest feasible endpoint from sample `0` is `2` (`0 → 3` fails at
sample `2`, error `2 > 1`; `0 → 4` fails at sample `2`, error `3/2 > 1`).
The greedy strategy that always takes the farthest feasible next vertex thus
starts `0 → 2`. From `2` only `2 → 3` and `3 → 4` remain (`2 → 4` fails at
sample `3`, error `3/2 > 1`), so greedy uses three segments: `0→2→3→4`.

The optimum is two segments, `0 → 1 → 4` (`1 → 4` is the line `y = 1`,
which passes within `1` of `y 2 = 2` and `y 3 = 0`). The labels
`d = (0, 1, 1, 2, 2)` are a certificate with `d 4 = 2`, so `IsOpt … 2` holds
by `PlaCert.isOpt_of_isCertificate`.

Consequently *no* optimal `2`-segment approximation can start with the
farthest feasible endpoint `2`: its second chord would have to be the
infeasible segment `2 → 4`.
-/

namespace PlaCert

/-- Abscissae `0, 1, 2, 3, 4, …`. -/
def grX : ℕ → ℚ := fun i => (i : ℚ)

/-- Ordinates `(0, 1, 2, 0, 1)` and `0` afterwards. -/
def grY : ℕ → ℚ := fun i =>
  if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 0 else if i = 4 then 1 else 0

/-- Candidate labels `d = (0, 1, 1, 2, 2)` and `0` afterwards. -/
def grD : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1
    else if i = 3 then 2 else if i = 4 then 2 else 0

theorem gr_x_strict : ∀ ⦃i j : ℕ⦄, i < j → j < 5 → grX i < grX j := by
  intro i j hij _
  norm_num [grX]
  exact_mod_cast hij

theorem gr_feas_01 : Feas grX grY 1 5 0 1 :=
  FeasChain.feas_succ (x := grX) (y := grY) (ε := 1) (n := 5) gr_x_strict (by norm_num)
    (i := 0) (by norm_num)

theorem gr_feas_12 : Feas grX grY 1 5 1 2 :=
  FeasChain.feas_succ (x := grX) (y := grY) (ε := 1) (n := 5) gr_x_strict (by norm_num)
    (i := 1) (by norm_num)

theorem gr_feas_23 : Feas grX grY 1 5 2 3 :=
  FeasChain.feas_succ (x := grX) (y := grY) (ε := 1) (n := 5) gr_x_strict (by norm_num)
    (i := 2) (by norm_num)

theorem gr_feas_34 : Feas grX grY 1 5 3 4 :=
  FeasChain.feas_succ (x := grX) (y := grY) (ε := 1) (n := 5) gr_x_strict (by norm_num)
    (i := 3) (by norm_num)

/-- The chord `0 → 2` passes through `(1, 1)` exactly. -/
theorem gr_feas_02 : Feas grX grY 1 5 0 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h0, h2⟩ := hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> norm_num [interp, grX, grY]

/-- The chord `1 → 4` is the line `y = 1`, within `1` of `y 2 = 2` and `y 3 = 0`. -/
theorem gr_feas_14 : Feas grX grY 1 5 1 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h4⟩ := hk
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> norm_num [interp, grX, grY]

/-- `0 → 3` fails at sample `2`: the chord is `y = 0`, error `2`. -/
theorem gr_not_feas_03 : ¬ Feas grX grY 1 5 0 3 := by
  intro h
  have h2 := h.2.2 2 (by rw [Finset.mem_Icc]; norm_num)
  norm_num [interp, grX, grY] at h2

/-- `0 → 4` fails at sample `2`: the chord value is `1/2`, error `3/2`. -/
theorem gr_not_feas_04 : ¬ Feas grX grY 1 5 0 4 := by
  intro h
  have h2 := h.2.2 2 (by rw [Finset.mem_Icc]; norm_num)
  norm_num [interp, grX, grY] at h2

/-- `1 → 3` fails at sample `2`: the chord value is `1/2`, error `3/2`. -/
theorem gr_not_feas_13 : ¬ Feas grX grY 1 5 1 3 := by
  intro h
  have h2 := h.2.2 2 (by rw [Finset.mem_Icc]; norm_num)
  norm_num [interp, grX, grY] at h2

/-- `2 → 4` fails at sample `3`: the chord value is `3/2`, error `3/2`. -/
theorem gr_not_feas_24 : ¬ Feas grX grY 1 5 2 4 := by
  intro h
  have h3 := h.2.2 3 (by rw [Finset.mem_Icc]; norm_num)
  norm_num [interp, grX, grY] at h3

/-- The labels `(0, 1, 1, 2, 2)` satisfy the certificate condition. -/
theorem gr_cert : IsCertificate grX grY 1 5 grD := by
  refine ⟨by norm_num [grD], ?_⟩
  intro i j hij
  have hi : i < 5 := lt_trans hij.1 hij.2.1
  have hj : j < 5 := hij.2.1
  interval_cases i <;> interval_cases j <;> norm_num [grD]
  all_goals
    exfalso
    first
      | exact absurd hij gr_not_feas_03
      | exact absurd hij gr_not_feas_04

/-- Vertices `[0, 1, 4]`. -/
def grV : Fin 3 → ℕ := ![0, 1, 4]

/-- The two-segment approximation `0 → 1 → 4`. -/
theorem gr_approx : Nonempty (Approx grX grY 1 5 2) := by
  refine ⟨⟨grV, ?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · intro t
    fin_cases t
    · simpa [grV] using gr_feas_01
    · simpa [grV] using gr_feas_14

/-- The optimum of the instance is `2`. -/
theorem gr_isOpt : IsOpt grX grY 1 5 2 :=
  isOpt_of_isCertificate gr_cert (by decide) gr_approx

/-- The farthest feasible endpoint from sample `0` is `2`. -/
theorem gr_farthest :
    Feas grX grY 1 5 0 2 ∧ ¬ Feas grX grY 1 5 0 3 ∧ ¬ Feas grX grY 1 5 0 4 :=
  ⟨gr_feas_02, gr_not_feas_03, gr_not_feas_04⟩

/-- No optimal two-segment approximation starts with the farthest feasible
endpoint `2` (its second chord would be the infeasible segment `2 → 4`). -/
theorem gr_farthest_first_not_optimal (a : Approx grX grY 1 5 2) :
    a.v ⟨1, by norm_num⟩ ≠ 2 := by
  intro h
  have h1 : Feas grX grY 1 5 (a.v ⟨1, by norm_num⟩) (a.v ⟨2, by norm_num⟩) := by
    simpa using a.feas ⟨1, by norm_num⟩
  have hlast : a.v ⟨2, by norm_num⟩ = 4 := by
    simpa using a.last
  rw [h, hlast] at h1
  exact gr_not_feas_24 h1

/-- **The farthest-feasible greedy rule is not optimal.** The instance has
optimum `2`, the first greedy step from `0` is allowed to reach `2` (and no
farther), yet no optimal two-segment approximation starts with `0 → 2`. -/
theorem gr_greedy_fails :
    IsOpt grX grY 1 5 2 ∧
      Feas grX grY 1 5 0 2 ∧ ¬ Feas grX grY 1 5 0 3 ∧ ¬ Feas grX grY 1 5 0 4 ∧
      ∀ a : Approx grX grY 1 5 2, a.v ⟨1, by norm_num⟩ ≠ 2 :=
  ⟨gr_isOpt, gr_farthest.1, gr_farthest.2.1, gr_farthest.2.2,
    gr_farthest_first_not_optimal⟩

end PlaCert
