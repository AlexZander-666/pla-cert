import PlaCert.Check
import PlaCert.Complete

/-!
# A computable DP solver (work in progress)

`dp I hx hε j` is the bottom-up shortest-path distance to sample `j` in the
feasible-segment DAG, computed with a decidable `Finset.min'` over predecessors.
The planned theorem is `dp_eq_dist`: the computable DP equals the
`Nat.find`-based distance of `PlaCert.Complete`, hence yields `IsOpt` and a
certificate accepted by `checkCert`.
-/

namespace PlaCert

theorem Instance.xAll_strict {n : ℕ} (I : Instance n) (hx : StrictMono I.x) :
    ∀ ⦃i j : ℕ⦄, i < j → j < n → I.xAll i < I.xAll j := by
  intro i j hij hj
  have hi : i < n := lt_trans hij hj
  rw [Instance.xAll_of_lt I hi, Instance.xAll_of_lt I hj]
  exact hx (by simpa using hij)

/-- Adjacent samples are always joined by a feasible segment. -/
theorem feasFin_adjacent {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    {m : ℕ} (hm : m + 1 < n) :
    FeasFin I ⟨m, lt_trans (Nat.lt_succ_self m) hm⟩ ⟨m + 1, hm⟩ := by
  have h := FeasChain.feas_succ (x := I.xAll) (y := I.yAll) (ε := I.eps) (n := n)
    (Instance.xAll_strict I hx) hε (i := m) hm
  exact (feasFin_iff_feas I ⟨m, lt_trans (Nat.lt_succ_self m) hm⟩ ⟨m + 1, hm⟩).2 (by
    simpa using h)

/-- The computable DP distance: `dp I hx hε j` is the minimum number of feasible
segments needed to reach sample `j` from `0`. -/
def dp {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps) :
    (j : Fin n) → ℕ :=
  fun j =>
    if h0 : j.val = 0 then 0 else
      1 + (Finset.min'
        (((Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ FeasFin I i j)).attach).image
          (fun i => dp I hx hε i.1))
        (by
          have hjpos : 0 < j.val := Nat.pos_of_ne_zero h0
          let m := j.val - 1
          have hm_lt : m < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
          have hm_succ : m + 1 = j.val := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
          have hmem : (⟨m, hm_lt⟩ : Fin n) ∈
              Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ FeasFin I i j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            have hadj := feasFin_adjacent I hx hε (m := m) (by rw [hm_succ]; exact j.isLt)
            have hj_eq : (⟨m + 1, (by rw [hm_succ]; exact j.isLt)⟩ : Fin n) = j := by
              apply Fin.ext
              exact hm_succ
            rw [hj_eq] at hadj
            exact hadj
          have hatt : (((Finset.univ.filter
              (fun i : Fin n => i.val < j.val ∧ FeasFin I i j)).attach)).Nonempty :=
            ⟨⟨⟨m, hm_lt⟩, hmem⟩, Finset.mem_attach _ _⟩
          exact Finset.image_nonempty.mpr hatt))
termination_by j => j.val
decreasing_by
  have hi := i.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega


/-- `dp` at a zero-index sample is zero. -/
@[simp] theorem dp_zero {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    {j : Fin n} (hj : j.val = 0) : dp I hx hε j = 0 := by
  rw [dp.eq_1]
  simp [hj]

/-- The DP step inequality: every feasible edge raises the distance by at most one. -/
theorem dp_le_of_feas {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    {i j : Fin n} (hij : FeasFin I i j) :
    dp I hx hε j ≤ dp I hx hε i + 1 := by
  have hj : j.val ≠ 0 := by
    have := hij.1
    omega
  rw [dp.eq_1]
  simp only [hj, dif_neg, not_false_eq_true]
  have hmem : dp I hx hε i ∈
      (Finset.image (fun i' : {x : Fin n // x ∈
          Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ FeasFin I i j)} =>
            dp I hx hε i'.1)
        (Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ FeasFin I i j)).attach) := by
    rw [Finset.mem_image]
    refine ⟨⟨i, ?_⟩, Finset.mem_attach _ _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij.1, hij⟩
  have hle := Finset.min'_le _ (dp I hx hε i) hmem
  omega

/-- An optimal predecessor exists for every non-zero sample. -/
theorem dp_pred_exists {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    {j : Fin n} (hj : j.val ≠ 0) :
    ∃ i : Fin n, i.val < j.val ∧ FeasFin I i j ∧
      dp I hx hε j = dp I hx hε i + 1 := by
  let s : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ FeasFin I i j)
  have hne : s.attach.Nonempty := by
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    let m := j.val - 1
    have hm_lt : m < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    have hm_succ : m + 1 = j.val := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
    have hmem : (⟨m, hm_lt⟩ : Fin n) ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_⟩
      have hadj := feasFin_adjacent I hx hε (m := m) (by rw [hm_succ]; exact j.isLt)
      have hj_eq : (⟨m + 1, (by rw [hm_succ]; exact j.isLt)⟩ : Fin n) = j := by
        apply Fin.ext
        exact hm_succ
      rw [hj_eq] at hadj
      exact hadj
    exact ⟨⟨⟨m, hm_lt⟩, hmem⟩, Finset.mem_attach _ _⟩
  have hmemImage : (s.attach.image (fun i => dp I hx hε i.1)).min'
      (Finset.image_nonempty.mpr hne) ∈
      s.attach.image (fun i => dp I hx hε i.1) :=
    Finset.min'_mem _ _
  obtain ⟨a, _, hval⟩ := Finset.mem_image.mp hmemImage
  have ha : a.1.val < j.val ∧ FeasFin I a.1 j := by
    have := a.2
    simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using this
  refine ⟨a.1, ha.1, ha.2, ?_⟩
  rw [dp.eq_1]
  simp only [hj, dif_neg, not_false_eq_true]
  rw [← hval]
  omega


/-- Every feasible chain from `0` to `b` has length at least `dp b`. -/
theorem dp_le_chain {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    (hn : 0 < n) {b m : ℕ} (c : Chain (Feas I.xAll I.yAll I.eps n) 0 b m) (hb : b < n) :
    dp I hx hε ⟨b, hb⟩ ≤ m := by
  have hbound : ∀ t : Fin (m + 1), c.v t < n := by
    intro t
    by_cases hzero : t.val = 0
    · have ht : t = 0 := Fin.ext hzero
      subst ht
      simpa [c.zero] using hn
    · obtain ⟨k, hk⟩ : ∃ k, t.val = k + 1 := ⟨t.val - 1, by omega⟩
      have hk_lt : k < m := by omega
      have hedge := c.edge ⟨k, hk_lt⟩
      have hk_lt' : k + 1 < m + 1 := by omega
      have ht_eq : t = ⟨k + 1, hk_lt'⟩ := Fin.ext hk
      have hlt : c.v ⟨k + 1, hk_lt'⟩ < n := by
        have h := hedge.2.1
        simpa using h
      simpa [ht_eq] using hlt
  have key : ∀ t : Fin (m + 1),
      dp I hx hε ⟨c.v t, hbound t⟩ ≤ t.val := by
    intro t
    induction t using Fin.induction with
    | zero =>
        have hv : (⟨c.v 0, hbound 0⟩ : Fin n) = ⟨0, (by simpa [c.zero] using hn)⟩ := by
          apply Fin.ext
          simp [c.zero]
        have h0 : dp I hx hε ⟨c.v 0, hbound 0⟩ = 0 := by
          rw [hv]
          exact dp_zero I hx hε rfl
        simp only [Fin.val_zero]
        omega
    | succ t ih =>
        have hedge : Feas I.xAll I.yAll I.eps n (c.v t.castSucc) (c.v t.succ) := c.edge t
        have hff : FeasFin I ⟨c.v t.castSucc, hbound t.castSucc⟩
            ⟨c.v t.succ, hbound t.succ⟩ :=
          (feasFin_iff_feas I _ _).2 (by simpa using hedge)
        have hstep := dp_le_of_feas I hx hε hff
        have ih' : dp I hx hε ⟨c.v t.castSucc, hbound t.castSucc⟩ ≤ t.val := by
          simpa using ih
        have hle : dp I hx hε ⟨c.v t.succ, hbound t.succ⟩ ≤ t.val + 1 := by
          exact le_trans hstep (Nat.add_le_add_right ih' 1)
        simpa using hle
  have hkey := key ⟨m, Nat.lt_succ_self m⟩
  have hlast : c.v ⟨m, Nat.lt_succ_self m⟩ = b := c.last
  simpa [hlast] using hkey


/-- Every sample has a feasible chain of length `dp`. -/
theorem exists_chain_dp {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps) :
    ∀ j : Fin n,
      Nonempty (Chain (Feas I.xAll I.yAll I.eps n) 0 j.val (dp I hx hε j)) := by
  intro j
  have key : ∀ m (hm : m < n),
      Nonempty (Chain (Feas I.xAll I.yAll I.eps n) 0 m (dp I hx hε ⟨m, hm⟩)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases h0 : m = 0
      · subst h0
        have hdp : dp I hx hε ⟨0, hm⟩ = 0 := dp_zero I hx hε rfl
        rw [hdp]
        exact ⟨Chain.empty _⟩
      · have hj0 : (⟨m, hm⟩ : Fin n).val ≠ 0 := h0
        obtain ⟨i, hi_lt, hfeas, hdp⟩ := dp_pred_exists I hx hε (j := ⟨m, hm⟩) hj0
        have hi_n : i.val < n := lt_trans hi_lt hm
        obtain ⟨c⟩ := ih i.val hi_lt hi_n
        have hfeas' : Feas I.xAll I.yAll I.eps n i.val m :=
          (feasFin_iff_feas I i ⟨m, hm⟩).1 hfeas
        refine ⟨?c⟩
        rw [hdp]
        exact c.snoc hfeas' hi_lt
  exact key j.val j.isLt

/-- The computable DP distance equals the `Nat.find`-based distance. -/
theorem dp_eq_dist {n : ℕ} (I : Instance n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    (j : Fin n) :
    dp I hx hε j =
      FeasChain.dist I.xAll I.yAll I.eps n (Instance.xAll_strict I hx) hε j.isLt := by
  have hxall := Instance.xAll_strict I hx
  apply Nat.le_antisymm
  · obtain ⟨c⟩ := FeasChain.dist_spec (x := I.xAll) (y := I.yAll) (ε := I.eps) (n := n)
      hxall hε j.isLt
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    simpa using dp_le_chain I hx hε hn c j.isLt
  · obtain ⟨c⟩ := exists_chain_dp I hx hε j
    simpa using FeasChain.dist_le (x := I.xAll) (y := I.yAll) (ε := I.eps) (n := n)
      hxall hε j.isLt c

/-- **The computable DP value is optimal.** -/
theorem dp_isOpt {n : ℕ} (I : Instance n) (hn : 0 < n) (hx : StrictMono I.x) (hε : 0 ≤ I.eps) :
    IsOpt I.xAll I.yAll I.eps n
      (dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hxall := Instance.xAll_strict I hx
  have hdist : dp I hx hε jlast =
      FeasChain.dist I.xAll I.yAll I.eps n hxall hε jlast.isLt :=
    dp_eq_dist I hx hε jlast
  obtain ⟨c⟩ := FeasChain.dist_spec (x := I.xAll) (y := I.yAll) (ε := I.eps) (n := n)
    hxall hε jlast.isLt
  have hc : Chain (Feas I.xAll I.yAll I.eps n) 0 (n - 1) (dp I hx hε jlast) := by
    simpa [hdist] using c
  let a : Approx I.xAll I.yAll I.eps n (dp I hx hε jlast) := hc.toApprox
  let d : ℕ → ℤ := fun i => if hi : i < n then (dp I hx hε ⟨i, hi⟩ : ℤ) else 0
  have hd0 : d 0 = 0 := by
    simp only [d, dif_pos hn]
    have hz : dp I hx hε ⟨0, hn⟩ = 0 := dp_zero I hx hε rfl
    rw [hz]
    rfl
  have hstep : ∀ i j : ℕ, Feas I.xAll I.yAll I.eps n i j → d j ≤ d i + 1 := by
    intro i j hij
    have hjn : j < n := hij.2.1
    have hin : i < n := lt_trans hij.1 hjn
    simp only [d, dif_pos hjn, dif_pos hin]
    have hff : FeasFin I ⟨i, hin⟩ ⟨j, hjn⟩ :=
      (feasFin_iff_feas I ⟨i, hin⟩ ⟨j, hjn⟩).2 (by simpa using hij)
    have hle : dp I hx hε ⟨j, hjn⟩ ≤ dp I hx hε ⟨i, hin⟩ + 1 := dp_le_of_feas I hx hε hff
    exact_mod_cast hle
  have hdl : d (n - 1) = (dp I hx hε jlast : ℤ) := by
    have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    simp only [d, dif_pos hn1]
    rfl
  exact isOpt_of_isCertificate ⟨hd0, hstep⟩ hdl ⟨a⟩


/-- Vertices of a feasible chain lie below `n`. -/
theorem chain_v_lt {n : ℕ} (I : Instance n) (hn : 0 < n) {b m : ℕ}
    (c : Chain (Feas I.xAll I.yAll I.eps n) 0 b m) :
    ∀ t : Fin (m + 1), c.v t < n := by
  intro t
  by_cases hzero : t.val = 0
  · have ht : t = 0 := Fin.ext hzero
    subst ht
    simpa [c.zero] using hn
  · obtain ⟨k, hk⟩ : ∃ k, t.val = k + 1 := ⟨t.val - 1, by omega⟩
    have hk_lt : k < m := by omega
    have hedge := c.edge ⟨k, hk_lt⟩
    have hk' : k + 1 < m + 1 := by omega
    have ht_eq : t = ⟨k + 1, hk'⟩ := Fin.ext hk
    have hlt : c.v ⟨k + 1, hk'⟩ < n := by
      have h := hedge.2.1
      simpa using h
    simpa [ht_eq] using hlt

/-- Turn a DP-length feasible chain to the last sample into a `Cert`. -/
noncomputable abbrev certOfChain {n : ℕ} (I : Instance n) (hn : 0 < n)
    (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    (c : Chain (Feas I.xAll I.yAll I.eps n) 0 (n - 1)
      (dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) : Cert n where
  k := dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  v := fun t => ⟨c.v t, chain_v_lt I hn c t⟩
  d := fun i => (dp I hx hε i : ℤ)

/-- The certificate assembled from a DP-length chain is accepted by `CertOk`. -/
theorem certOfChain_ok {n : ℕ} (I : Instance n) (hn : 0 < n)
    (hx : StrictMono I.x) (hε : 0 ≤ I.eps)
    (c : Chain (Feas I.xAll I.yAll I.eps n) 0 (n - 1)
      (dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    CertOk I (certOfChain I hn hx hε c) := by
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [certOfChain]
  · exact c.mono
  · show c.v (0 : Fin (dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + 1)) = 0
    exact c.zero
  · exact c.last
  · have hzero : (⟨c.v (0 : Fin (dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + 1)),
        chain_v_lt I hn c 0⟩ : Fin n) = ⟨0, hn⟩ := by
      apply Fin.ext
      exact c.zero
    rw [hzero]
    have hz : dp I hx hε ⟨0, hn⟩ = 0 := dp_zero I hx hε rfl
    rw [hz]
    rfl
  · have hlast : (⟨c.v (Fin.last (dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)),
        chain_v_lt I hn c (Fin.last _)⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      apply Fin.ext
      exact c.last
    rw [hlast]
  · intro t
    have he := c.edge t
    exact (feasFin_iff_feas I _ _).2 (by simpa using he)
  · intro i j hij
    have hle := dp_le_of_feas I hx hε hij
    exact_mod_cast hle

/-- A certificate produced from the DP (noncomputable witness extraction). -/
noncomputable abbrev dpCert {n : ℕ} (I : Instance n) (hn : 0 < n)
    (hx : StrictMono I.x) (hε : 0 ≤ I.eps) : Cert n :=
  certOfChain I hn hx hε
    (Classical.choice (exists_chain_dp I hx hε
      (j := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)))

/-- **Verified solver output.** The certificate built from the DP is accepted by
`checkCert` and its objective is the DP value at the last sample. -/
theorem dpCert_spec {n : ℕ} (I : Instance n) (hn : 0 < n)
    (hx : StrictMono I.x) (hε : 0 ≤ I.eps) :
    checkCert I (dpCert I hn hx hε) = true ∧
      (dpCert I hn hx hε).k = dp I hx hε ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  constructor
  · unfold checkCert
    exact decide_eq_true_iff.mpr (certOfChain_ok I hn hx hε _)
  · rfl

end PlaCert
