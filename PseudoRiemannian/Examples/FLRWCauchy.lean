import PseudoRiemannian.Examples.FLRWCore

/-!
# The slice `t = −1` is a noncompact timelike Cauchy set of contracting dust FLRW

For a future timelike velocity `v` at `p`, `v⁰ > 0` and `a(t)² |v⃗|² < (v⁰)²`. Hence `t` is
strictly increasing along piecewise timelike curves, and `t + k xⁱ` is increasing wherever
`k² ≤ a(t)²`. Since `a` is decreasing on `t < 0` with `a(−1) = 1`, a curve staying in `t ≤ −1`
(resp. in `−1 ≤ t ≤ t(0)` for parameters `≤ 0`) has all coordinates monotone-bounded and
converges to a point with `t < 0`, contradicting inextendibility. The IVT gives the crossing.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.FLRWWitness

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

/-! ## Velocities of curves in the open subset `FM` -/

theorem vel_eq (γ : ℝ → FM) (t : ℝ) (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) = deriv (fun s => (γ s).1) t := by
  simp only [mfderiv, h, ite_true, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  simp
  rfl

/-! ## The scale factor is decreasing -/

theorem sa_anti {t t' : ℝ} (htt : t ≤ t') (ht' : t' < 0) : sa t' ≤ sa t := by
  unfold sa
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

theorem one_le_sa {t : ℝ} (ht : t ≤ -1) : 1 ≤ sa t := by
  have := sa_anti ht (by norm_num)
  rwa [sa_neg_one] at this

/-! ## Pointwise cone estimates -/

theorem fG_e0 (p v : V) : fG p v e0 = -(v 0) := by
  rw [fG_apply]
  simp [e0]

theorem tl_facts {p : V} {v : V} (h1 : fG p v v < 0) (h2 : fG p v e0 < 0) :
    0 < v 0 ∧ sa (p 0) ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) < v 0 ^ 2 := by
  rw [fG_e0] at h2
  rw [fG_apply] at h1
  refine ⟨by linarith, by nlinarith⟩

/-! ## Monotone functions along piecewise timelike curves -/

/-- `φ` increases along every future timelike velocity at points satisfying `Q`. -/
def Good (φ : V → ℝ) (Q : V → Prop) : Prop :=
  ∀ (c : ℝ → V) (s : ℝ) (v : V), HasDerivAt c v s → c s ∈ dom → Q (c s) →
    fG (c s) v v < 0 → fG (c s) v e0 < 0 → ∃ e, 0 < e ∧ HasDerivAt (fun u => φ (c u)) e s

theorem good_T : Good (fun p => p 0) (fun _ => True) := by
  intro c s v hc _ _ h1 h2
  exact ⟨v 0, (tl_facts h1 h2).1, hasDerivAt_pi.mp hc 0⟩

theorem good_A (k : ℝ) (i : Fin 3) :
    Good (fun p => p 0 + k * p i.succ) (fun p => k ^ 2 ≤ sa (p 0) ^ 2) := by
  intro c s v hc _ hQ h1 h2
  obtain ⟨hv0, hS⟩ := tl_facts h1 h2
  have hi := hasDerivAt_pi.mp hc
  refine ⟨_, ?_, (hi 0).add ((hi i.succ).const_mul k)⟩
  have hvi : v i.succ ^ 2 ≤ v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hS0 : 0 ≤ v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have a1 : k ^ 2 * v i.succ ^ 2 ≤ k ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) :=
    mul_le_mul_of_nonneg_left hvi (sq_nonneg k)
  have a2 : k ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) ≤
      sa (c s 0) ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) :=
    mul_le_mul_of_nonneg_right hQ hS0
  have h4 : (k * v i.succ) ^ 2 < v 0 ^ 2 := by rw [mul_pow]; linarith
  linarith [(abs_lt_of_sq_lt_sq' h4 hv0.le).1]

theorem join {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected) {a b c : ℝ}
    (h1 : StrictMonoOn g (Icc a b ∩ S)) (h2 : StrictMonoOn g (Icc b c ∩ S)) :
    StrictMonoOn g (Icc a c ∩ S) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨⟨hx.1.1, hxy.le.trans hyb⟩, hx.2⟩ ⟨⟨hy.1.1, hyb⟩, hy.2⟩ hxy
  by_cases hxb : b ≤ x
  · exact h2 ⟨⟨hxb, hx.1.2⟩, hx.2⟩ ⟨⟨hxb.trans hxy.le, hy.1.2⟩, hy.2⟩ hxy
  rw [not_le] at hyb hxb
  have hbS : b ∈ S := hS.out hx.2 hy.2 ⟨hxb.le, hyb.le⟩
  have hab : a ≤ b := hx.1.1.trans hxb.le
  have hbc : b ≤ c := hyb.le.trans hy.1.2
  exact (h1 ⟨⟨hx.1.1, hxb.le⟩, hx.2⟩ ⟨⟨hab, le_rfl⟩, hbS⟩ hxb).trans
    (h2 ⟨⟨le_rfl, hbc⟩, hbS⟩ ⟨⟨hyb.le, hy.1.2⟩, hy.2⟩ hyb)

theorem chain {g : ℝ → ℝ} {P : ℝ → ℝ → Prop} {S : Set ℝ} (hS : S.OrdConnected)
    (hP : ∀ a b, P a b → a < b ∧ StrictMonoOn g (Icc a b ∩ S)) {a b : ℝ}
    (h : Relation.ReflTransGen P a b) : a ≤ b ∧ StrictMonoOn g (Icc a b ∩ S) := by
  induction h with
  | refl =>
    refine ⟨le_rfl, ?_⟩
    intro x hx y hy hxy
    exact absurd (hy.1.2.trans hx.1.1) (not_le.mpr hxy)
  | tail _ hbc ih =>
    obtain ⟨hab, h1⟩ := ih
    obtain ⟨hbc', h2⟩ := hP _ _ hbc
    exact ⟨hab.trans hbc'.le, join hS h1 h2⟩

theorem unit_mono {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (h : ∀ n : ℤ, StrictMonoOn g (Icc (n : ℝ) (n + 1) ∩ S)) : StrictMonoOn g S := by
  have hk : ∀ (n : ℤ) (k : ℕ), StrictMonoOn g (Icc (n : ℝ) (n + k) ∩ S) := by
    intro n k
    induction k with
    | zero =>
      intro x hx y hy hxy
      simp only [Nat.cast_zero, add_zero] at hx hy
      exact absurd (hy.1.2.trans hx.1.1) (not_le.mpr hxy)
    | succ k ih =>
      have h2 := h (n + k)
      push_cast at h2
      have := join hS ih h2
      push_cast
      rwa [← add_assoc]
  intro x hx y hy hxy
  obtain ⟨N, hN⟩ := exists_nat_ge (max |x| |y|)
  have hx' := abs_le.mp ((le_max_left _ _).trans hN)
  have hy' := abs_le.mp ((le_max_right _ _).trans hN)
  have := hk (-(N : ℤ)) (2 * N)
  push_cast at this
  exact this ⟨⟨hx'.1, by linarith [hx'.2]⟩, hx⟩ ⟨⟨hy'.1, by linarith [hy'.2]⟩, hy⟩ hxy

theorem piece_mono {φ : V → ℝ} {Q : V → Prop} (hφ : Good φ Q) {f : ℝ → FM} {a b : ℝ}
    {S : Set ℝ} (hS : S.OrdConnected) (hQ : ∀ t ∈ S, Q (f t).1)
    (h : flrw.TimelikePieceOn W0 f a b) :
    a < b ∧ StrictMonoOn (fun t => φ (f t).1) (Icc a b ∩ S) := by
  obtain ⟨hab, γ, m, d, hm, hγ, heq⟩ := h
  refine ⟨hab, ?_⟩
  have hderiv : ∀ t ∈ Icc a b ∩ S,
      ∃ e, 0 < e ∧ HasDerivAt (fun u => φ (γ (m * u + d)).1) e t := by
    intro t ht
    obtain ⟨hc, hv1, hv2⟩ := hγ t ht.1
    have hc' : ContMDiffAt 𝓘(ℝ, ℝ) I 1 (fun s => (γ s).1) (m * t + d) :=
      contMDiff_subtype_val.contMDiffAt.comp _ hc
    have hdiff : DifferentiableAt ℝ (fun s => (γ s).1) (m * t + d) :=
      (contMDiffAt_iff_contDiffAt.mp hc').differentiableAt (by norm_num)
    have hvel := vel_eq γ (m * t + d) (hc.mdifferentiableAt (by norm_num))
    have hft : f t = γ (m * t + d) := heq ht.1
    have hv1' : fG (γ (m * t + d)).1 (deriv (fun s => (γ s).1) (m * t + d))
        (deriv (fun s => (γ s).1) (m * t + d)) < 0 := by
      erw [hvel] at hv1
      exact hv1
    have hv2' : fG (γ (m * t + d)).1 (deriv (fun s => (γ s).1) (m * t + d)) e0 < 0 := by
      erw [hvel] at hv2
      exact hv2
    obtain ⟨e, he, hde⟩ := hφ (fun s => (γ s).1) (m * t + d) _ hdiff.hasDerivAt
      (mem_dom _) (by rw [← hft]; exact hQ t ht.2) hv1' hv2'
    refine ⟨e * m, mul_pos he hm, ?_⟩
    have haff : HasDerivAt (fun u : ℝ => m * u + d) m t := by
      simpa using ((hasDerivAt_id t).const_mul m).add_const d
    exact hde.comp t haff
  have hD : Convex ℝ (Icc a b ∩ S) := by
    have := hS
    exact convex_iff_ordConnected.mpr inferInstance
  have hmono : StrictMonoOn (fun u => φ (γ (m * u + d)).1) (Icc a b ∩ S) := by
    apply strictMonoOn_of_deriv_pos hD
    · intro x hx
      obtain ⟨e, -, he⟩ := hderiv x hx
      exact he.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨e, he, hde⟩ := hderiv x (interior_subset hx)
      rw [hde.deriv]
      exact he
  intro x hx y hy hxy
  show φ (f x).1 < φ (f y).1
  rw [heq hx.1, heq hy.1]
  exact hmono hx hy hxy

theorem curve_mono {φ : V → ℝ} {Q : V → Prop} (hφ : Good φ Q) {f : ℝ → FM}
    (hf : flrw.PiecewiseTimelike W0 f) {S : Set ℝ} (hS : S.OrdConnected)
    (hQ : ∀ t ∈ S, Q (f t).1) : StrictMonoOn (fun t => φ (f t).1) S :=
  unit_mono hS fun n => (chain hS (fun _ _ h => piece_mono hφ hS hQ h) (hf.2 n)).2

/-! ## Convergence of monotone-bounded coordinates -/

theorem tendsto_of_monotoneOn {g : ℝ → ℝ} {t₀ : ℝ} (hg : MonotoneOn g (Ici t₀))
    (hb : BddAbove (g '' Ici t₀)) : ∃ c, Tendsto g atTop (𝓝 c) := by
  have hm : Monotone (fun t => g (max t t₀)) := fun s t hst =>
    hg (Set.mem_Ici.mpr (le_max_right s t₀))
      (Set.mem_Ici.mpr (le_max_right t t₀)) (max_le_max hst le_rfl)
  have hb' : BddAbove (range fun t => g (max t t₀)) := by
    obtain ⟨Bd, hB⟩ := hb
    exact ⟨Bd, by rintro _ ⟨t, rfl⟩; exact hB ⟨_, Set.mem_Ici.mpr (le_max_right _ _), rfl⟩⟩
  refine ⟨_, (tendsto_atTop_ciSup hm hb').congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [max_eq_left ht]

/-- If `g`, `g + k h`, `g − k h` are monotone on `[t₀, ∞)` (`k > 0`) and `g ≤ Bd` there,
then `g` and `h` converge at `+∞`. -/
theorem conv_aux {g h : ℝ → ℝ} {k t₀ Bd : ℝ} (hk : 0 < k) (hg : MonotoneOn g (Ici t₀))
    (h1 : MonotoneOn (fun t => g t + k * h t) (Ici t₀))
    (h2 : MonotoneOn (fun t => g t + -k * h t) (Ici t₀))
    (hb : ∀ t, t₀ ≤ t → g t ≤ Bd) :
    ∃ G H, Tendsto g atTop (𝓝 G) ∧ Tendsto h atTop (𝓝 H) ∧ g t₀ ≤ G ∧ G ≤ Bd := by
  obtain ⟨G, hG⟩ := tendsto_of_monotoneOn hg ⟨Bd, by rintro _ ⟨t, ht, rfl⟩; exact hb t ht⟩
  have b1 : BddAbove ((fun t => g t + k * h t) '' Ici t₀) := by
    refine ⟨2 * Bd - (g t₀ + -k * h t₀), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have e1 := h2 (Set.mem_Ici.mpr le_rfl) ht ht
    have e2 := hb t ht
    simp only at e1 ⊢
    linarith
  have b2 : BddAbove ((fun t => g t + -k * h t) '' Ici t₀) := by
    refine ⟨2 * Bd - (g t₀ + k * h t₀), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have e1 := h1 (Set.mem_Ici.mpr le_rfl) ht ht
    have e2 := hb t ht
    simp only at e1 ⊢
    linarith
  obtain ⟨c1, hc1⟩ := tendsto_of_monotoneOn h1 b1
  obtain ⟨c2, hc2⟩ := tendsto_of_monotoneOn h2 b2
  have ev : ∀ᶠ t in atTop, t₀ ≤ t := eventually_ge_atTop t₀
  refine ⟨G, (c1 - c2) / (2 * k), hG, ((hc1.sub hc2).div_const (2 * k)).congr fun t => ?_,
    ge_of_tendsto hG (ev.mono fun t ht => hg (Set.mem_Ici.mpr le_rfl) ht ht),
    le_of_tendsto hG (ev.mono fun t ht => hb t ht)⟩
  field_simp
  ring

/-! ## The slice `t = −1` is a timelike Cauchy set -/

theorem flrw_timelikeCauchy : flrw.TimelikeCauchy W0 C0 := by
  intro f hf hbot htop
  have hdom : ∀ t, (f t).1 ∈ dom := fun t => mem_dom (f t)
  have hT : StrictMono (fun t => (f t).1 0) :=
    strictMonoOn_univ.mp (curve_mono good_T hf ordConnected_univ (fun _ _ => trivial))
  have hA : ∀ (S : Set ℝ), S.OrdConnected → ∀ k : ℝ,
      (∀ t ∈ S, k ^ 2 ≤ sa ((f t).1 0) ^ 2) →
      ∀ i : Fin 3, MonotoneOn (fun t => (f t).1 0 + k * (f t).1 i.succ) S :=
    fun S hS k hk i => (curve_mono (good_A k i) hf hS hk).monotoneOn
  -- future end: `t` exceeds `−1`
  have hfut : ∃ t, -1 < (f t).1 0 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hQ : ∀ k : ℝ, k ^ 2 = 1 → ∀ t ∈ (univ : Set ℝ), k ^ 2 ≤ sa ((f t).1 0) ^ 2 := by
      intro k hk t _
      rw [hk]
      have := one_le_sa (h t)
      nlinarith
    have hc : ∀ i : Fin 3, ∃ G H, Tendsto (fun t => (f t).1 0) atTop (𝓝 G) ∧
        Tendsto (fun t => (f t).1 i.succ) atTop (𝓝 H) ∧ (f 0).1 0 ≤ G ∧ G ≤ -1 := by
      intro i
      exact conv_aux (k := 1) one_pos (hT.monotone.monotoneOn _)
        ((hA univ ordConnected_univ 1 (hQ 1 (by norm_num)) i).mono (subset_univ _))
        ((hA univ ordConnected_univ (-1) (hQ (-1) (by norm_num)) i).mono (subset_univ _))
        (fun t _ => h t)
    choose G H hG hH _ hG1 using hc
    let ps : V := Fin.cons (G 0) H
    have hps : ps ∈ dom := by
      show ps 0 < 0
      have := hG1 0
      simp only [ps, Fin.cons_zero]
      linarith
    have tP : Tendsto (fun t => (f t).1) atTop (𝓝 ps) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [ps] using hG 0
      · simpa [ps] using hH i
    exact htop ⟨ps, hps⟩ (tendsto_subtype_rng.mpr tP)
  -- past end: `t` drops below `−1`
  have hpast : ∃ t, (f t).1 0 < -1 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    set τ := (f 0).1 0 with hτ
    have hτ0 : τ < 0 := hdom 0
    set k := sa τ with hk
    have hk0 : 0 < k := sa_pos hτ0
    have hQ : ∀ k' : ℝ, k' ^ 2 = k ^ 2 → ∀ t ∈ Iic (0 : ℝ),
        k' ^ 2 ≤ sa ((f t).1 0) ^ 2 := by
      intro k' hk' t ht
      rw [hk']
      have hle : (f t).1 0 ≤ τ := hT.monotone ht
      have := sa_anti hle hτ0
      exact pow_le_pow_left₀ hk0.le this 2
    have m1 := fun i => hA (Iic 0) ordConnected_Iic k (hQ k rfl) i
    have m2 := fun i => hA (Iic 0) ordConnected_Iic (-k) (hQ (-k) (by ring)) i
    have hc : ∀ i : Fin 3, ∃ G H, Tendsto (fun s => -(f (-s)).1 0) atTop (𝓝 G) ∧
        Tendsto (fun s => -(f (-s)).1 i.succ) atTop (𝓝 H) ∧ -(f (-0)).1 0 ≤ G ∧ G ≤ 1 := by
      intro i
      refine conv_aux (k := k) hk0 ?_ ?_ ?_ (fun t _ => by linarith [h (-t)])
      · intro s _ t _ hst
        have := hT.monotone (neg_le_neg hst)
        simp only at this ⊢
        linarith
      · intro s hs t ht hst
        have := m1 i (Set.mem_Iic.mpr (neg_nonpos.mpr ht))
          (Set.mem_Iic.mpr (neg_nonpos.mpr hs)) (neg_le_neg hst)
        simp only at this ⊢
        linarith
      · intro s hs t ht hst
        have := m2 i (Set.mem_Iic.mpr (neg_nonpos.mpr ht))
          (Set.mem_Iic.mpr (neg_nonpos.mpr hs)) (neg_le_neg hst)
        simp only at this ⊢
        linarith
    choose G H hG hH hG0 _ using hc
    let ps : V := Fin.cons (-G 0) (fun i => -H i)
    have hps : ps ∈ dom := by
      show ps 0 < 0
      have := hG0 0
      simp only [neg_zero] at this
      simp only [ps, Fin.cons_zero]
      linarith
    have tP : Tendsto (fun t => (f t).1) atBot (𝓝 ps) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · have := ((hG 0).comp tendsto_neg_atBot_atTop).neg
        simpa [ps, Function.comp_def] using this
      · have := ((hH i).comp tendsto_neg_atBot_atTop).neg
        simpa [ps, Function.comp_def] using this
    exact hbot ⟨ps, hps⟩ (tendsto_subtype_rng.mpr tP)
  obtain ⟨tb, htb⟩ := hfut
  obtain ⟨ta, hta⟩ := hpast
  have hab : ta ≤ tb := (hT.lt_iff_lt.mp (hta.trans htb)).le
  have hcont : Continuous fun t => (f t).1 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp hf.1)
  obtain ⟨t, -, ht0⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hta.le, htb.le⟩
  refine ⟨t, ht0, fun s hs => hT.injective ?_⟩
  have hs' : (f s).1 0 = -1 := hs
  show (f s).1 0 = (f t).1 0
  rw [hs']
  exact ht0.symm

/-! ## The slice is noncompact -/

instance C0_noncompact : NoncompactSpace C0 := by
  rw [← not_compactSpace_iff]
  intro hc
  have hK : IsCompact (range fun x : C0 => (x.1 : FM).1) :=
    isCompact_range (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨Rr, hR⟩ := hK.isBounded.exists_norm_le
  set a : ℝ := max Rr 1 + 1 with ha
  have ha0 : 0 < a := by have := le_max_right Rr 1; linarith
  let q : V := fun i => if i = 0 then -1 else if i = 1 then a else 0
  have hq1 : q 1 = a := by simp [q]
  have hq0 : q 0 = -1 := by simp [q]
  have hq : q ∈ dom := by
    show q 0 < 0
    rw [hq0]; norm_num
  have hmem : (⟨q, hq⟩ : FM) ∈ C0 := hq0
  have h1 := hR _ ⟨⟨⟨q, hq⟩, hmem⟩, rfl⟩
  have h2 : ‖q 1‖ ≤ ‖q‖ := norm_le_pi_norm q 1
  rw [hq1, Real.norm_eq_abs, abs_of_pos ha0] at h2
  have : Rr < a := by have := le_max_left Rr 1; linarith
  simp only at h1
  linarith

end PseudoRiemannian.Penrose.FLRWWitness
