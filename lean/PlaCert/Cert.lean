import PlaCert.Basic

/-!
# Lower-bound certificates for minimum-segment piecewise-linear approximation

A certificate is an integer labelling `d : ℕ → ℤ` with `d 0 = 0` such that every
feasible segment `i → j` satisfies `d j ≤ d i + 1`.

The main theorem `certificate_sound` proves that if `d (n - 1) = k`, then every
feasible approximation has at least `k` segments. The proof is the potential
argument along the DAG path corresponding to the approximation
(`PlaCert.dagPath_label_le`): labels can rise by at most one per edge, so after
`m` edges the label at `n - 1` is at most `m`.

Together with an explicit feasible approximation with `k` segments, this proves
that `k` is the exact minimum (`PlaCert.isOpt_of_certificate`).
-/

namespace PlaCert

/-- A lower-bound certificate for the minimum-segment problem: `d 0 = 0` and
every feasible segment raises the integer label by at most one. -/
def IsCertificate (x y : ℕ → ℚ) (ε : ℚ) (n : ℕ) (d : ℕ → ℤ) : Prop :=
  d 0 = 0 ∧ ∀ i j, Feas x y ε n i j → d j ≤ d i + 1

/-- Potential argument on an abstract DAG path: if labels start at `0` and rise
by at most one along every edge, then a length-`m` path from `0` to `n - 1`
ends at a label at most `m`. -/
theorem dagPath_label_le {R : ℕ → ℕ → Prop} {n m : ℕ} {d : ℕ → ℤ}
    (h0 : d 0 = 0) (hstep : ∀ i j, R i j → d j ≤ d i + 1)
    (p : DagPath R n m) : d (n - 1) ≤ (m : ℤ) := by
  have key : ∀ t : ℕ, (ht : t ≤ m) →
      d (p.v ⟨t, Nat.lt_succ_of_le ht⟩) ≤ (t : ℤ) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp [p.zero, h0]
    | succ t ih =>
      intro ht
      have htm : t < m := Nat.lt_of_succ_le ht
      have hle : t ≤ m := Nat.le_of_succ_le ht
      have hedge : R (p.v ⟨t, by omega⟩) (p.v ⟨t + 1, by omega⟩) := by
        simpa using p.edge ⟨t, htm⟩
      have h1 : d (p.v ⟨t + 1, by omega⟩) ≤ d (p.v ⟨t, by omega⟩) + 1 :=
        hstep _ _ hedge
      have h2 : d (p.v ⟨t, by omega⟩) ≤ (t : ℤ) := ih hle
      calc d (p.v ⟨t + 1, by omega⟩)
          ≤ d (p.v ⟨t, by omega⟩) + 1 := h1
        _ ≤ (t : ℤ) + 1 := by omega
        _ = ((t + 1 : ℕ) : ℤ) := by omega
  have h := key m le_rfl
  have hlast : p.v ⟨m, Nat.lt_succ_of_le le_rfl⟩ = n - 1 := p.last
  simpa [hlast] using h

/-- **Soundness of the lower-bound certificate.** If `d 0 = 0`, every feasible
segment `i → j` satisfies `d j ≤ d i + 1`, and `d (n - 1) = k`, then any
feasible approximation with `m` segments satisfies `k ≤ m`. -/
theorem certificate_sound {x y : ℕ → ℚ} {ε : ℚ} {n m k : ℕ} {d : ℕ → ℤ}
    (h0 : d 0 = 0) (hstep : ∀ i j, Feas x y ε n i j → d j ≤ d i + 1)
    (hk : d (n - 1) = k) (a : Approx x y ε n m) : k ≤ m := by
  have h := dagPath_label_le h0 hstep a.toDagPath
  rw [hk] at h
  omega

/-- **Soundness, stated with `IsCertificate`.** -/
theorem certificate_sound' {x y : ℕ → ℚ} {ε : ℚ} {n m k : ℕ} {d : ℕ → ℤ}
    (hc : IsCertificate x y ε n d) (hk : d (n - 1) = k) (a : Approx x y ε n m) :
    k ≤ m :=
  certificate_sound hc.1 hc.2 hk a

/-- `IsOpt x y ε n k` says that `k` is exactly the minimum number of segments of
a feasible approximation: a feasible `k`-segment approximation exists, and no
feasible approximation has fewer segments. -/
def IsOpt (x y : ℕ → ℚ) (ε : ℚ) (n k : ℕ) : Prop :=
  Nonempty (Approx x y ε n k) ∧ ∀ m, Nonempty (Approx x y ε n m) → k ≤ m

/-- Upper-bound witness (a feasible approximation with `k` segments) plus a
lower-bound certificate with `d (n - 1) = k` prove exact optimality. -/
theorem isOpt_of_certificate {x y : ℕ → ℚ} {ε : ℚ} {n k : ℕ} {d : ℕ → ℤ}
    (h0 : d 0 = 0) (hstep : ∀ i j, Feas x y ε n i j → d j ≤ d i + 1)
    (hk : d (n - 1) = k) (ha : Nonempty (Approx x y ε n k)) :
    IsOpt x y ε n k := by
  refine ⟨ha, ?_⟩
  rintro m ⟨a⟩
  exact certificate_sound h0 hstep hk a

/-- **Optimality from a certificate object.** -/
theorem isOpt_of_isCertificate {x y : ℕ → ℚ} {ε : ℚ} {n k : ℕ} {d : ℕ → ℤ}
    (hc : IsCertificate x y ε n d) (hk : d (n - 1) = k)
    (ha : Nonempty (Approx x y ε n k)) : IsOpt x y ε n k :=
  isOpt_of_certificate hc.1 hc.2 hk ha

/-- A certificate whose value at `n - 1` is `k` rules out every approximation
with `m < k` segments. -/
theorem no_approx_of_lt {x y : ℕ → ℚ} {ε : ℚ} {n m k : ℕ} {d : ℕ → ℤ}
    (h0 : d 0 = 0) (hstep : ∀ i j, Feas x y ε n i j → d j ≤ d i + 1)
    (hk : d (n - 1) = k) (hm : m < k) : ¬ Nonempty (Approx x y ε n m) := by
  rintro ⟨a⟩
  have := certificate_sound h0 hstep hk a
  omega

end PlaCert
