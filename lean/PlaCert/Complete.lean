import PlaCert.Cert

/-!
# Completeness: an optimal approximation has a certificate

For an input with strictly increasing rational abscissae and `ε ≥ 0`, feasible
approximations always exist (use every adjacent pair). Let `dist b` be the
minimum number of feasible segments needed to reach sample `b` from sample `0`.
Then `d i := dist i` (and `0` above the sample range) is a certificate, and
`d (n - 1)` equals the optimal number of segments.

The main results:

* `certificate_exists`: any optimal `k` admits a certificate with `d (n - 1) = k`.
* `isOpt_iff_cert_and_approx`: `k` is optimal iff a feasible `k`-segment
  approximation exists and a certificate with `d (n - 1) = k` exists.

Together with `PlaCert.certificate_sound`, this shows the certificate format is
both sound and complete for the minimum-segment problem.
-/

namespace PlaCert

attribute [local instance] Classical.propDecidable

/-- A directed chain of length `m` from `a` to `b` in a graph with edge relation
`R`: vertices `v 0 < v 1 < ⋯ < v m` with endpoints `a`, `b`. -/
structure Chain (R : ℕ → ℕ → Prop) (a b m : ℕ) where
  v : Fin (m + 1) → ℕ
  mono : StrictMono v
  zero : v 0 = a
  last : v (Fin.last m) = b
  edge : ∀ t : Fin m, R (v t.castSucc) (v t.succ)

namespace Chain

variable {R : ℕ → ℕ → Prop} {a b m : ℕ}

/-- The empty chain at `0`. -/
def empty (R : ℕ → ℕ → Prop) : Chain R 0 0 0 where
  v := fun _ => 0
  mono := by
    intro i j hij
    have h := hij
    rw [Fin.lt_def] at h
    omega
  zero := rfl
  last := rfl
  edge := by
    intro t
    exact Fin.elim0 t

/-- Extend a chain by one edge. The new endpoint strictly exceeds the old
one, so strict monotonicity is preserved. -/
def snoc (c : Chain R a b m) {c' : ℕ} (h : R b c') (hb : b < c') :
    Chain R a c' (m + 1) where
  v := Fin.snoc (α := fun _ => ℕ) c.v c'
  mono := by
    intro i j hij
    have hle_last : ∀ t : Fin (m + 1), c.v t ≤ b := by
      intro t
      have hle : t ≤ Fin.last m := Fin.le_last t
      have hmono := c.mono.monotone hle
      simpa [c.last] using hmono
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · have hne : i ≠ Fin.last (m + 1) := by
        intro h
        rw [h] at hij
        exact absurd hij (not_lt_of_ge (Fin.le_last j'.castSucc))
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      have hlt : i' < j' := by
        simpa using hij
      simpa [Fin.snoc_castSucc] using c.mono hlt
    · have hne : i ≠ Fin.last (m + 1) := by
        intro h
        rw [h] at hij
        exact absurd hij (lt_irrefl _)
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      have h1 : c.v i' ≤ b := hle_last i'
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
  zero := by
    change Fin.snoc (α := fun _ => ℕ) c.v c' (0 : Fin (m + 1)).castSucc = a
    rw [Fin.snoc_castSucc, c.zero]
  last := by
    change Fin.snoc (α := fun _ => ℕ) c.v c' (Fin.last (m + 1)) = c'
    rw [Fin.snoc_last]
  edge := by
    intro t
    rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
    · have hcast : (t'.castSucc : Fin (m + 1)).succ = t'.succ.castSucc := rfl
      have hv1 : Fin.snoc (α := fun _ => ℕ) c.v c' ((t'.castSucc : Fin (m + 1)).castSucc) =
          c.v t'.castSucc := Fin.snoc_castSucc (α := fun _ => ℕ) c' c.v t'.castSucc
      have hv2 : Fin.snoc (α := fun _ => ℕ) c.v c' ((t'.castSucc : Fin (m + 1)).succ) =
          c.v t'.succ := by
        rw [hcast]
        exact Fin.snoc_castSucc (α := fun _ => ℕ) c' c.v t'.succ
      rw [hv1, hv2]
      exact c.edge t'
    · have hv1 : Fin.snoc (α := fun _ => ℕ) c.v c'
          ((Fin.last m : Fin (m + 1)).castSucc) = c.v (Fin.last m) :=
        Fin.snoc_castSucc (α := fun _ => ℕ) c' c.v (Fin.last m)
      have hv2 : Fin.snoc (α := fun _ => ℕ) c.v c'
          ((Fin.last m : Fin (m + 1)).succ) = c' := by
        have hlast : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
        rw [hlast]
        exact Fin.snoc_last (α := fun _ => ℕ) c' c.v
      rw [hv1, hv2, c.last]
      exact h

end Chain

/-- An approximation is a chain from `0` to `n - 1`. -/
def Approx.toChain {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ} (a : Approx x y ε n m) :
    Chain (Feas x y ε n) 0 (n - 1) m where
  v := a.v
  mono := a.mono
  zero := a.zero
  last := a.last
  edge := a.feas

/-- A chain from `0` to `n - 1` is an approximation. -/
def Chain.toApprox {x y : ℕ → ℚ} {ε : ℚ} {n m : ℕ}
    (c : Chain (Feas x y ε n) 0 (n - 1) m) : Approx x y ε n m where
  v := c.v
  mono := c.mono
  zero := c.zero
  last := c.last
  feas := c.edge

namespace FeasChain

variable {x y : ℕ → ℚ} {ε : ℚ} {n : ℕ}

/-- The segment between two adjacent samples is always feasible, provided the
abscissae increase there and `ε ≥ 0`: there are no interior sample points, and
at both endpoints the chord agrees with the sample. -/
theorem feas_succ (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    {i : ℕ} (hi : i + 1 < n) : Feas x y ε n i (i + 1) := by
  refine ⟨Nat.lt_succ_self i, hi, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk' : k = i ∨ k = i + 1 := by omega
  rcases hk' with rfl | rfl
  · simp [interp]
    exact hε
  · have hne : x (i + 1) - x i ≠ 0 := by
      have hlt : x i < x (i + 1) := hx (Nat.lt_succ_self i) hi
      exact sub_ne_zero.mpr (ne_of_gt hlt)
    have hval : interp x y i (i + 1) (i + 1) = y (i + 1) := by
      rw [interp, mul_div_cancel_right₀ _ hne]
      ring
    rw [hval, sub_self, abs_zero]
    exact hε

/-- Every sample `b < n` is reachable from `0` by a feasible chain. -/
theorem exists_chain (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    {b : ℕ} (hb : b < n) : ∃ m, Nonempty (Chain (Feas x y ε n) 0 b m) := by
  induction b with
  | zero => exact ⟨0, ⟨Chain.empty _⟩⟩
  | succ b ih =>
      obtain ⟨m, ⟨c⟩⟩ := ih (Nat.lt_of_succ_lt hb)
      have hfeas : Feas x y ε n b (b + 1) := feas_succ hx hε hb
      exact ⟨m + 1, ⟨c.snoc hfeas (Nat.lt_succ_self b)⟩⟩

/-- Shortest feasible-chain length to sample `b`. -/
noncomputable def dist (x y : ℕ → ℚ) (ε : ℚ) (n : ℕ)
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    {b : ℕ} (hb : b < n) : ℕ :=
  Nat.find (exists_chain (x := x) (y := y) (ε := ε) (n := n) hx hε hb)

theorem dist_zero (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    (h0 : 0 < n) : dist x y ε n hx hε h0 = 0 := by
  unfold dist
  rw [Nat.find_eq_zero (p := fun m => Nonempty (Chain (Feas x y ε n) 0 0 m))]
  exact ⟨Chain.empty (Feas x y ε n)⟩

theorem dist_spec (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    {b : ℕ} (hb : b < n) :
    Nonempty (Chain (Feas x y ε n) 0 b (dist x y ε n hx hε hb)) := by
  unfold dist
  exact Nat.find_spec (exists_chain (x := x) (y := y) (ε := ε) (n := n) hx hε hb)

theorem dist_le (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    {b : ℕ} (hb : b < n) {m : ℕ} (c : Chain (Feas x y ε n) 0 b m) :
    dist x y ε n hx hε hb ≤ m := by
  unfold dist
  exact Nat.find_min' (exists_chain (x := x) (y := y) (ε := ε) (n := n) hx hε hb) ⟨c⟩

/-- The distance labelling, extended by `0` outside the sample range. -/
noncomputable def potential (x y : ℕ → ℚ) (ε : ℚ) (n : ℕ)
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε) (i : ℕ) : ℤ :=
  if h : i < n then (dist x y ε n hx hε h : ℤ) else 0

theorem potential_zero (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε) :
    potential x y ε n hx hε 0 = 0 := by
  unfold potential
  split_ifs with h
  · rw [dist_zero hx hε h]
    rfl
  · rfl

/-- Every feasible edge raises the distance label by at most one. -/
theorem potential_le_succ (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    {i j : ℕ} (hij : Feas x y ε n i j) :
    potential x y ε n hx hε j ≤ potential x y ε n hx hε i + 1 := by
  have hjt : j < n := hij.2.1
  have hit : i < j := hij.1
  have hnt : i < n := lt_trans hit hjt
  simp only [potential, dif_pos hjt, dif_pos hnt]
  have hle : dist x y ε n hx hε hjt ≤ dist x y ε n hx hε hnt + 1 := by
    obtain ⟨c⟩ := dist_spec (x := x) (y := y) (ε := ε) (n := n) hx hε hnt
    exact dist_le hx hε hjt (c.snoc hij hit)
  omega

/-- The distance label at `n - 1` equals the optimal number of segments. -/
theorem potential_last (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε)
    (hn : 1 ≤ n) {k : ℕ} (hopt : IsOpt x y ε n k) :
    potential x y ε n hx hε (n - 1) = k := by
  have hlt : n - 1 < n := by omega
  simp only [potential, dif_pos hlt]
  have hle1 : dist x y ε n hx hε hlt ≤ k := by
    obtain ⟨a⟩ := hopt.1
    exact dist_le hx hε hlt a.toChain
  have hle2 : k ≤ dist x y ε n hx hε hlt := by
    obtain ⟨c⟩ := dist_spec (x := x) (y := y) (ε := ε) (n := n) hx hε hlt
    exact hopt.2 _ ⟨c.toApprox⟩
  omega

end FeasChain

/-- **Completeness.** If `k` is the minimum number of segments of a feasible
approximation (and the sample abscissae increase, `ε ≥ 0`, `n ≥ 1`), then a
lower-bound certificate with `d (n - 1) = k` exists. -/
theorem certificate_exists {x y : ℕ → ℚ} {ε : ℚ} {n k : ℕ}
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (hopt : IsOpt x y ε n k) :
    ∃ d : ℕ → ℤ, IsCertificate x y ε n d ∧ d (n - 1) = k := by
  refine ⟨FeasChain.potential x y ε n hx hε, ?_, ?_⟩
  · refine ⟨FeasChain.potential_zero hx hε, ?_⟩
    intro i j hij
    exact FeasChain.potential_le_succ hx hε hij
  · exact FeasChain.potential_last hx hε hn hopt

/-- **Exactness of the certificate format.** Under the standing well-formedness
hypotheses, `k` is optimal iff a feasible `k`-segment approximation exists and
a certificate with `d (n - 1) = k` exists. -/
theorem isOpt_iff_cert_and_approx {x y : ℕ → ℚ} {ε : ℚ} {n k : ℕ}
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε) (hn : 1 ≤ n) :
    IsOpt x y ε n k ↔
      (∃ d : ℕ → ℤ, IsCertificate x y ε n d ∧ d (n - 1) = k) ∧
        Nonempty (Approx x y ε n k) := by
  constructor
  · intro hopt
    exact ⟨certificate_exists hx hε hn hopt, hopt.1⟩
  · rintro ⟨⟨d, hc, hk⟩, ha⟩
    exact isOpt_of_isCertificate hc hk ha

/-- Every optimal approximation is certified by the distance potential: the
certificate value at `n - 1` is `k`, and `k` is at most the number of segments
of any feasible approximation. -/
theorem optimal_approx_certified {x y : ℕ → ℚ} {ε : ℚ} {n k : ℕ}
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j < n → x i < x j) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (hopt : IsOpt x y ε n k) {m : ℕ} (a : Approx x y ε n m) :
    (FeasChain.potential x y ε n hx hε) (n - 1) = k ∧ k ≤ m := by
  refine ⟨FeasChain.potential_last hx hε hn hopt, ?_⟩
  exact hopt.2 m ⟨a⟩

end PlaCert
