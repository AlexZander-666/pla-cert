import PlaCert.Complete

/-!
# A computable certificate checker

`checkCert I C` is a Boolean certificate checker for an instance `I : Instance n`
with samples indexed by `Fin n`.  It evaluates the feasibility of every
consecutive witness segment and the label inequality on every feasible segment
using decidable rational arithmetic, and `checkCert_sound` proves that
`checkCert I C = true` implies `IsOpt` for the induced integer-indexed instance.

This is the Lean-side counterpart of `scripts/check_certificate.py`: the Python
checker remains the independent executable used for external certificates; this
module gives a computable checker inside Lean whose acceptance is sound by
kernel-checked proof.
-/

namespace PlaCert

/-- Input instance with `n` samples on `Fin n`. -/
structure Instance (n : ℕ) where
  x : Fin n → ℚ
  y : Fin n → ℚ
  eps : ℚ

/-- Extend a `Fin n`-indexed function to `ℕ → ℚ` (zero outside the range). -/
def pad {n : ℕ} (f : Fin n → ℚ) : ℕ → ℚ :=
  fun k => if h : k < n then f ⟨k, h⟩ else 0

def Instance.xAll {n : ℕ} (I : Instance n) : ℕ → ℚ := pad I.x
def Instance.yAll {n : ℕ} (I : Instance n) : ℕ → ℚ := pad I.y

@[simp] theorem pad_of_lt {n : ℕ} (f : Fin n → ℚ) {k : ℕ} (h : k < n) :
    pad f k = f ⟨k, h⟩ := dif_pos h

theorem Instance.xAll_of_lt {n : ℕ} (I : Instance n) {k : ℕ} (h : k < n) :
    I.xAll k = I.x ⟨k, h⟩ := pad_of_lt I.x h

theorem Instance.yAll_of_lt {n : ℕ} (I : Instance n) {k : ℕ} (h : k < n) :
    I.yAll k = I.y ⟨k, h⟩ := pad_of_lt I.y h

/-- Feasibility of a segment between two `Fin n` indices, with the same
definition as `Feas` on the padded functions. -/
def FeasFin {n : ℕ} (I : Instance n) (i j : Fin n) : Prop :=
  i.val < j.val ∧
    ∀ k : Fin n, i.val ≤ k.val → k.val ≤ j.val →
      |interp I.xAll I.yAll i.val j.val k.val - I.yAll k.val| ≤ I.eps

theorem feasFin_iff_feas {n : ℕ} (I : Instance n) (i j : Fin n) :
    FeasFin I i j ↔ Feas I.xAll I.yAll I.eps n i.val j.val := by
  unfold FeasFin Feas
  constructor
  · rintro ⟨hij, h⟩
    refine ⟨hij, j.isLt, ?_⟩
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hklt : k < n := lt_of_le_of_lt hk.2 j.isLt
    exact h ⟨k, hklt⟩ hk.1 hk.2
  · rintro ⟨hij, _, h⟩
    refine ⟨hij, ?_⟩
    intro k hik hkj
    have hklt : k.val < n := lt_of_le_of_lt hkj j.isLt
    have hmem : k.val ∈ Finset.Icc i.val j.val := by
      rw [Finset.mem_Icc]
      exact ⟨hik, hkj⟩
    exact h k.val hmem

instance instDecidableFeasFin {n : ℕ} (I : Instance n) (i j : Fin n) :
    Decidable (FeasFin I i j) := by
  unfold FeasFin
  infer_instance

/-- A candidate certificate on `Fin n`. -/
structure Cert (n : ℕ) where
  k : ℕ
  v : Fin (k + 1) → Fin n
  d : Fin n → ℤ

/-- All conditions a certificate must satisfy, as a decidable proposition. -/
def CertOk {n : ℕ} (I : Instance n) (C : Cert n) : Prop :=
  0 < n ∧
  StrictMono (fun t : Fin (C.k + 1) => (C.v t).val) ∧
  (C.v 0).val = 0 ∧
  (C.v (Fin.last C.k)).val = n - 1 ∧
  C.d (C.v 0) = 0 ∧
  C.d (C.v (Fin.last C.k)) = (C.k : ℤ) ∧
  (∀ t : Fin C.k, FeasFin I (C.v t.castSucc) (C.v t.succ)) ∧
  (∀ i j : Fin n, FeasFin I i j → C.d j ≤ C.d i + 1)

instance instDecidableCertOk {n : ℕ} (I : Instance n) (C : Cert n) :
    Decidable (CertOk I C) := by
  unfold CertOk
  infer_instance

/-- The computable checker. -/
def checkCert {n : ℕ} (I : Instance n) (C : Cert n) : Bool :=
  decide (CertOk I C)

/-- **Soundness of the computable checker.** If `checkCert I C` returns `true`,
then `C.k` is the exact minimum number of segments for `I.xAll, I.yAll, I.eps`. -/
theorem checkCert_sound {n : ℕ} (I : Instance n) (C : Cert n)
    (h : checkCert I C = true) :
    IsOpt I.xAll I.yAll I.eps n C.k := by
  unfold checkCert at h
  have hok : CertOk I C := of_decide_eq_true h
  obtain ⟨hn, hmono, hv0, hvlast, hd0, hdlast, hpath, hpot⟩ := hok
  let v : Fin (C.k + 1) → ℕ := fun t => (C.v t).val
  have hfeas : ∀ t : Fin C.k,
      Feas I.xAll I.yAll I.eps n (v t.castSucc) (v t.succ) :=
    fun t => (feasFin_iff_feas I (C.v t.castSucc) (C.v t.succ)).1 (hpath t)
  let a : Approx I.xAll I.yAll I.eps n C.k :=
    ⟨v, hmono, hv0, hvlast, hfeas⟩
  let d : ℕ → ℤ := fun i => if hi : i < n then C.d ⟨i, hi⟩ else 0
  have hzero : d 0 = 0 := by
    have h0 : (0 : ℕ) < n := by
      rw [← hv0]
      exact (C.v 0).isLt
    simp only [d, dif_pos h0]
    have hidx : (⟨0, h0⟩ : Fin n) = C.v 0 := by
      apply Fin.ext
      simpa using hv0.symm
    rw [hidx, hd0]
  have hstep : ∀ i j : ℕ, Feas I.xAll I.yAll I.eps n i j → d j ≤ d i + 1 := by
    intro i j hij
    have hjn : j < n := hij.2.1
    have hij' : i < j := hij.1
    have hin : i < n := lt_trans hij' hjn
    simp only [d, dif_pos hjn, dif_pos hin]
    have hff : FeasFin I ⟨i, hin⟩ ⟨j, hjn⟩ :=
      (feasFin_iff_feas I ⟨i, hin⟩ ⟨j, hjn⟩).2 (by simpa using hij)
    exact hpot ⟨i, hin⟩ ⟨j, hjn⟩ hff
  have hlast : d (n - 1) = (C.k : ℤ) := by
    have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    simp only [d, dif_pos hn1]
    have hidx : (⟨n - 1, hn1⟩ : Fin n) = C.v (Fin.last C.k) := by
      apply Fin.ext
      simpa using hvlast.symm
    rw [hidx, hdlast]
  exact isOpt_of_isCertificate ⟨hzero, hstep⟩ hlast ⟨a⟩

/-! ### Completeness of the computable checker -/

/-- **Completeness of the computable checker.** For a well-formed instance
(`0 < n`, strictly increasing `x`, `ε ≥ 0`), every optimal `k` has a certificate
that `checkCert` accepts. -/
theorem checkCert_complete {n : ℕ} (I : Instance n) (hn : 0 < n)
    (hx : StrictMono I.x) (hε : 0 ≤ I.eps) {k : ℕ}
    (hopt : IsOpt I.xAll I.yAll I.eps n k) :
    ∃ C : Cert n, checkCert I C = true ∧ C.k = k := by
  have hxall : ∀ ⦃i j : ℕ⦄, i < j → j < n → I.xAll i < I.xAll j := by
    intro i j hij hj
    have hi : i < n := lt_trans hij hj
    rw [Instance.xAll_of_lt I hi, Instance.xAll_of_lt I hj]
    exact hx (by simpa using hij)
  obtain ⟨d, hd, hdlast⟩ := certificate_exists hxall hε hn hopt
  obtain ⟨a⟩ := hopt.1
  let vFin : Fin (k + 1) → Fin n := fun t =>
    ⟨a.v t, by
      have hle : a.v t ≤ a.v (Fin.last k) := a.mono.monotone (Fin.le_last t)
      rw [a.last] at hle
      omega⟩
  let dFin : Fin n → ℤ := fun i => d i.val
  let C : Cert n := ⟨k, vFin, dFin⟩
  have hok : CertOk I C := by
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [C, vFin] using a.mono
    · simpa [C, vFin] using a.zero
    · simpa [C, vFin] using a.last
    · simpa [C, vFin, dFin, a.zero] using hd.1
    · simpa [C, vFin, dFin, a.last] using hdlast
    · intro t
      exact (feasFin_iff_feas I (C.v t.castSucc) (C.v t.succ)).2 (by
        simpa [C, vFin] using a.feas t)
    · intro i j hij
      have hfeas : Feas I.xAll I.yAll I.eps n i.val j.val :=
        (feasFin_iff_feas I i j).1 hij
      simpa [C, dFin] using hd.2 i.val j.val hfeas
  have hcheck : checkCert I C = true := by
    unfold checkCert
    exact decide_eq_true_iff.mpr hok
  exact ⟨C, hcheck, rfl⟩

/-- Exactness of the computable checker: `k` is optimal iff some certificate
with `k` segments is accepted by `checkCert`. -/
theorem isOpt_iff_checkCert {n : ℕ} (I : Instance n) (hn : 0 < n)
    (hx : StrictMono I.x) (hε : 0 ≤ I.eps) {k : ℕ} :
    IsOpt I.xAll I.yAll I.eps n k ↔
      ∃ C : Cert n, checkCert I C = true ∧ C.k = k := by
  constructor
  · intro hopt
    exact checkCert_complete I hn hx hε hopt
  · rintro ⟨C, hC, hk⟩
    rw [← hk]
    exact checkCert_sound I C hC

end PlaCert
