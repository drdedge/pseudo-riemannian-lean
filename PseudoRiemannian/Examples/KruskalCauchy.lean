import PseudoRiemannian.Examples.KruskalCore

/-! # The noncompact Kruskal Cauchy slice at time zero -/

noncomputable section

namespace PseudoRiemannian.Penrose.KruskalWitness

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

/-! ## Velocities of curves in the open subset `KM` -/

theorem vel_eq (γ : ℝ → KM) (t : ℝ) (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) = deriv (fun s => (γ s).1) t := by
  simp only [mfderiv, h, ite_true, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  simp
  rfl

/-! ## Pointwise cone estimates -/

/-- The bound `ρ² (1 + F/r²)` controlling the spatial velocity. -/
def G (p : V) : ℝ := rho2 p * (1 + kF p / kr p ^ 2)

theorem alg (F r ρ v0 S D : ℝ) (hF : 0 < F) (hr : 0 < r) (hρ : 0 < ρ) (hCS : D ^ 2 ≤ ρ * S)
    (h : -F * (v0 * v0) + r ^ 2 / ρ * S + (F - r ^ 2) / ρ ^ 2 * (D * D) < 0) :
    D ^ 2 < v0 ^ 2 * ρ ^ 2 ∧ S < ρ * (1 + F / r ^ 2) * v0 ^ 2 := by
  have h1 : -F * v0 ^ 2 * ρ ^ 2 + r ^ 2 * ρ * S + (F - r ^ 2) * D ^ 2 < 0 := by
    have := mul_lt_mul_of_pos_right h (pow_pos hρ 2)
    rw [zero_mul] at this
    convert this using 1
    field_simp
  have hD : D ^ 2 < v0 ^ 2 * ρ ^ 2 := by
    have a1 : r ^ 2 * D ^ 2 ≤ r ^ 2 * (ρ * S) := mul_le_mul_of_nonneg_left hCS (sq_nonneg r)
    have : F * D ^ 2 < F * (v0 ^ 2 * ρ ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left this hF.le
  refine ⟨hD, ?_⟩
  have a1 : 0 ≤ F * D ^ 2 := by positivity
  have a2 : r ^ 2 * D ^ 2 < r ^ 2 * (v0 ^ 2 * ρ ^ 2) := mul_lt_mul_of_pos_left hD (by positivity)
  have key : r ^ 2 * ρ * S < (F + r ^ 2) * ρ ^ 2 * v0 ^ 2 := by nlinarith
  have e : ρ * (1 + F / r ^ 2) * v0 ^ 2 = (F + r ^ 2) * ρ ^ 2 * v0 ^ 2 / (r ^ 2 * ρ) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by positivity)]
  linarith

theorem kG_e0 (p v : V) : kG p v e0 = -kF p * v 0 := by
  rw [kG_apply]
  simp [e0]

theorem tl_facts {p : V} (hp : p ∈ dom) {v : V} (h1 : kG p v v < 0) (h2 : kG p v e0 < 0) :
    0 < v 0 ∧ (p 1 * v 1 + p 2 * v 2 + p 3 * v 3) ^ 2 < v 0 ^ 2 * rho2 p ^ 2 ∧
      v 1 * v 1 + v 2 * v 2 + v 3 * v 3 < G p * v 0 ^ 2 := by
  have hF : 0 < kF p := kF_pos ⟨p, hp⟩
  have hr : 0 < kr p := kr_pos ⟨p, hp⟩
  have hρ : 0 < rho2 p := hp.1
  rw [kG_e0] at h2
  have hv0 : 0 < v 0 := by nlinarith
  rw [kG_apply] at h1
  have hCS : (p 1 * v 1 + p 2 * v 2 + p 3 * v 3) ^ 2 ≤
      rho2 p * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) := by
    unfold rho2
    nlinarith [sq_nonneg (p 1 * v 2 - p 2 * v 1), sq_nonneg (p 1 * v 3 - p 3 * v 1),
      sq_nonneg (p 2 * v 3 - p 3 * v 2)]
  obtain ⟨a, b⟩ := alg (kF p) (kr p) (rho2 p) (v 0) _ _ hF hr hρ hCS h1
  exact ⟨hv0, a, b⟩

/-! ## Monotone functions along piecewise timelike curves -/

/-- `φ` increases along every future timelike velocity at points satisfying `Q`. -/
def Good (φ : V → ℝ) (Q : V → Prop) : Prop :=
  ∀ (c : ℝ → V) (s : ℝ) (v : V), HasDerivAt c v s → c s ∈ dom → Q (c s) →
    kG (c s) v v < 0 → kG (c s) v e0 < 0 → ∃ e, 0 < e ∧ HasDerivAt (fun u => φ (c u)) e s

theorem good_T : Good (fun p => p 0) (fun _ => True) := by
  intro c s v hc hd _ h1 h2
  exact ⟨v 0, (tl_facts hd h1 h2).1, hasDerivAt_pi.mp hc 0⟩

theorem hasDerivAt_rho2 {c : ℝ → V} {v : V} {s : ℝ} (hc : HasDerivAt c v s) :
    HasDerivAt (fun u => rho2 (c u)) (2 * (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3)) s := by
  have hi := hasDerivAt_pi.mp hc
  have := (((hi 1).pow 2).add ((hi 2).pow 2)).add ((hi 3).pow 2)
  show HasDerivAt (fun u => c u 1 ^ 2 + c u 2 ^ 2 + c u 3 ^ 2) _ s
  convert this using 1
  norm_num
  ring

theorem good_X (σ : ℝ) (hσ : σ ^ 2 ≤ 1) : Good (fun p => p 0 + σ * kX p) (fun _ => True) := by
  intro c s v hc hd _ h1 h2
  obtain ⟨hv0, hD, -⟩ := tl_facts hd h1 h2
  have hρ : 0 < rho2 (c s) := hd.1
  have hX : HasDerivAt (fun u => kX (c u))
      (2 * (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3) / rho2 (c s) / 2) s :=
    ((hasDerivAt_rho2 hc).log hρ.ne').div_const 2
  refine ⟨_, ?_, (hasDerivAt_pi.mp hc 0).add (hX.const_mul σ)⟩
  set D := c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3
  have h3 : (2 * D / rho2 (c s) / 2) ^ 2 < v 0 ^ 2 := by
    rw [show 2 * D / rho2 (c s) / 2 = D / rho2 (c s) by ring, div_pow,
      div_lt_iff₀ (by positivity)]
    exact hD
  have h4 : (σ * (2 * D / rho2 (c s) / 2)) ^ 2 < v 0 ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg (2 * D / rho2 (c s) / 2))]
  linarith [(abs_lt_of_sq_lt_sq' h4 hv0.le).1]

theorem good_A (k : ℝ) (i : Fin 3) :
    Good (fun p => p 0 + k * p i.succ) (fun p => k ^ 2 * G p < 1) := by
  intro c s v hc hd hQ h1 h2
  obtain ⟨hv0, -, hS⟩ := tl_facts hd h1 h2
  have hi := hasDerivAt_pi.mp hc
  refine ⟨_, ?_, (hi 0).add ((hi i.succ).const_mul k)⟩
  have hvi : v i.succ ^ 2 ≤ v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have a1 : k ^ 2 * v i.succ ^ 2 ≤ k ^ 2 * (G (c s) * v 0 ^ 2) :=
    mul_le_mul_of_nonneg_left (hvi.trans hS.le) (sq_nonneg k)
  have a2 : k ^ 2 * G (c s) * v 0 ^ 2 < 1 * v 0 ^ 2 :=
    mul_lt_mul_of_pos_right hQ (by positivity)
  have h4 : (k * v i.succ) ^ 2 < v 0 ^ 2 := by rw [mul_pow]; nlinarith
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

theorem piece_mono {φ : V → ℝ} {Q : V → Prop} (hφ : Good φ Q) {f : ℝ → KM} {a b : ℝ}
    {S : Set ℝ} (hS : S.OrdConnected) (hQ : ∀ t ∈ S, Q (f t).1)
    (h : kruskal.TimelikePieceOn W0 f a b) :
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
    have hv1' : kG (γ (m * t + d)).1 (deriv (fun s => (γ s).1) (m * t + d))
        (deriv (fun s => (γ s).1) (m * t + d)) < 0 := by
      erw [hvel] at hv1
      exact hv1
    have hv2' : kG (γ (m * t + d)).1 (deriv (fun s => (γ s).1) (m * t + d)) e0 < 0 := by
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

theorem curve_mono {φ : V → ℝ} {Q : V → Prop} (hφ : Good φ Q) {f : ℝ → KM}
    (hf : kruskal.PiecewiseTimelike W0 f) {S : Set ℝ} (hS : S.OrdConnected)
    (hQ : ∀ t ∈ S, Q (f t).1) : StrictMonoOn (fun t => φ (f t).1) S :=
  unit_mono hS fun n => (chain hS (fun _ _ h => piece_mono hφ hS hQ h) (hf.2 n)).2

/-! ## Convergence of a curve whose time stays bounded -/

theorem continuous_rho2 : Continuous rho2 := by
  unfold rho2
  fun_prop

theorem rho2_eq_exp {p : V} (hp : 0 < rho2 p) : rho2 p = Real.exp (2 * kX p) := by
  unfold kX
  rw [show 2 * (Real.log (rho2 p) / 2) = Real.log (rho2 p) by ring, Real.exp_log hp]

theorem kX_continuousAt {p : V} (hp : 0 < rho2 p) : ContinuousAt kX p := by
  unfold kX
  exact ((continuous_rho2.continuousAt).log hp.ne').div_const 2

theorem tendsto_of_monotoneOn {g : ℝ → ℝ} {t₀ : ℝ} (hg : MonotoneOn g (Ici t₀))
    (hb : BddAbove (g '' Ici t₀)) : ∃ c, Tendsto g atTop (𝓝 c) := by
  have hm : Monotone (fun t => g (max t t₀)) := fun s t hst =>
    hg (Set.mem_Ici.mpr (le_max_right s t₀))
      (Set.mem_Ici.mpr (le_max_right t t₀)) (max_le_max hst le_rfl)
  have hb' : BddAbove (range fun t => g (max t t₀)) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, by rintro _ ⟨t, rfl⟩; exact hB ⟨_, Set.mem_Ici.mpr (le_max_right _ _), rfl⟩⟩
  refine ⟨_, (tendsto_atTop_ciSup hm hb').congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [max_eq_left ht]

theorem conv_future (P : ℝ → V) (hdom : ∀ t, P t ∈ dom) (hT0 : ∀ t, P t 0 ≤ 0)
    (hU : Monotone (fun t => P t 0 - kX (P t))) (hV : Monotone (fun t => P t 0 + kX (P t)))
    (hA : ∀ k t₀ : ℝ, (∀ t, t₀ ≤ t → k ^ 2 * G (P t) < 1) → ∀ i : Fin 3,
      MonotoneOn (fun t => P t 0 + k * P t i.succ) (Ici t₀)) :
    ∃ p ∈ dom, Tendsto P atTop (𝓝 p) := by
  have bU : BddAbove (range fun t => P t 0 - kX (P t)) := by
    refine ⟨max (P 0 0 - kX (P 0)) (-(P 0 0 + kX (P 0))), ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total t 0 with ht | ht
    · exact (hU ht).trans (le_max_left _ _)
    · have h1 := hV ht
      have h2 := hT0 t
      simp only at h1
      exact le_max_of_le_right (by linarith)
  have bV : BddAbove (range fun t => P t 0 + kX (P t)) := by
    refine ⟨max (P 0 0 + kX (P 0)) (-(P 0 0 - kX (P 0))), ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total t 0 with ht | ht
    · exact (hV ht).trans (le_max_left _ _)
    · have h1 := hU ht
      have h2 := hT0 t
      simp only at h1
      exact le_max_of_le_right (by linarith)
  obtain ⟨Us, tU⟩ : ∃ Us, Tendsto (fun t => P t 0 - kX (P t)) atTop (𝓝 Us) :=
    ⟨_, tendsto_atTop_ciSup hU bU⟩
  obtain ⟨Vs, tV⟩ : ∃ Vs, Tendsto (fun t => P t 0 + kX (P t)) atTop (𝓝 Vs) :=
    ⟨_, tendsto_atTop_ciSup hV bV⟩
  have hU0 : P 0 0 - kX (P 0) ≤ Us := hU.ge_of_tendsto tU 0
  have hV0 : P 0 0 + kX (P 0) ≤ Vs := hV.ge_of_tendsto tV 0
  have tT : Tendsto (fun t => P t 0) atTop (𝓝 ((Us + Vs) / 2)) :=
    ((tU.add tV).div_const 2).congr fun t => by ring
  have tX : Tendsto (fun t => kX (P t)) atTop (𝓝 ((Vs - Us) / 2)) :=
    ((tV.sub tU).div_const 2).congr fun t => by ring
  have hsum : Us + Vs ≤ 0 :=
    le_of_tendsto' (tU.add tV) fun t => by linarith [hT0 t]
  have hprod : Us * Vs < 1 := by
    have h0 : -1 < kw (P 0) := (hdom 0).2
    have e : kw (P 0) = -((P 0 0 - kX (P 0)) * (P 0 0 + kX (P 0))) := by unfold kw; ring
    rw [e] at h0
    by_cases hu : Us ≤ 0
    · by_cases hv : Vs ≤ 0
      · nlinarith [mul_nonneg (sub_nonneg.mpr hU0) (by linarith : (0 : ℝ) ≤ -(P 0 0 + kX (P 0))),
          mul_nonneg (by linarith : (0 : ℝ) ≤ -Us) (sub_nonneg.mpr hV0)]
      · nlinarith
    · nlinarith
  set Xs := (Vs - Us) / 2 with hXs
  set Ts := (Us + Vs) / 2 with hTs
  have hws : -1 < Xs ^ 2 - Ts ^ 2 := by
    have : Xs ^ 2 - Ts ^ 2 = -(Us * Vs) := by rw [hXs, hTs]; ring
    linarith
  set ws := Xs ^ 2 - Ts ^ 2 with hws_def
  have tw : Tendsto (fun t => kw (P t)) atTop (𝓝 ws) := (tX.pow 2).sub (tT.pow 2)
  have trK : Tendsto (fun t => kr (P t)) atTop (𝓝 (rK ws)) :=
    (rK_contDiffOn.continuousOn.continuousAt (Ioi_mem_nhds hws)).tendsto.comp tw
  set rs := rK ws with hrs_def
  have hrs : 0 < rs := rK_pos hws
  have tF : Tendsto (fun t => kF (P t)) atTop (𝓝 (4 * Real.exp (-rs) / rs)) :=
    (tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp trK.neg)).div trK hrs.ne'
  have tρ : Tendsto (fun t => rho2 (P t)) atTop (𝓝 (Real.exp (2 * Xs))) :=
    ((Real.continuous_exp.tendsto _).comp (tX.const_mul 2)).congr fun t =>
      (rho2_eq_exp (hdom t).1).symm
  have tG : Tendsto (fun t => G (P t)) atTop
      (𝓝 (Real.exp (2 * Xs) * (1 + 4 * Real.exp (-rs) / rs / rs ^ 2))) :=
    tρ.mul (tendsto_const_nhds.add (tF.div (trK.pow 2) (by positivity)))
  set Gs := Real.exp (2 * Xs) * (1 + 4 * Real.exp (-rs) / rs / rs ^ 2)
  set K := max (Gs + 1) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (tG.eventually (gt_mem_nhds (lt_of_lt_of_le (lt_add_one Gs) (le_max_left _ _))))
  have hk : ∀ k : ℝ, k ^ 2 = 1 / K ^ 2 → ∀ t, t₀ ≤ t → k ^ 2 * G (P t) < 1 := by
    intro k hk t ht
    have h1 := ht₀ t ht
    rw [hk, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  have hy : ∀ i : Fin 3, ∃ c, Tendsto (fun t => P t i.succ) atTop (𝓝 c) := by
    intro i
    have m1 := hA (1 / K) t₀ (hk _ (by ring)) i
    have m2 := hA (-(1 / K)) t₀ (hk _ (by ring)) i
    have b1 : BddAbove ((fun t => P t 0 + 1 / K * P t i.succ) '' Ici t₀) := by
      refine ⟨-(P t₀ 0 + -(1 / K) * P t₀ i.succ), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have h1 := m2 (Set.mem_Ici.mpr le_rfl) ht ht
      have h2 := hT0 t
      simp only at h1 ⊢
      linarith
    have b2 : BddAbove ((fun t => P t 0 + -(1 / K) * P t i.succ) '' Ici t₀) := by
      refine ⟨-(P t₀ 0 + 1 / K * P t₀ i.succ), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have h1 := m1 (Set.mem_Ici.mpr le_rfl) ht ht
      have h2 := hT0 t
      simp only at h1 ⊢
      linarith
    obtain ⟨c1, h1⟩ := tendsto_of_monotoneOn m1 b1
    obtain ⟨c2, h2⟩ := tendsto_of_monotoneOn m2 b2
    have hK0 : 0 < K := by linarith
    refine ⟨(c1 - c2) / (2 / K), ((h1.sub h2).div_const (2 / K)).congr fun t => ?_⟩
    field_simp
    ring
  choose ys hys using hy
  let ps : V := Fin.cons Ts ys
  have tP : Tendsto P atTop (𝓝 ps) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [ps] using tT
    · simpa [ps] using hys i
  have hρs : rho2 ps = Real.exp (2 * Xs) :=
    tendsto_nhds_unique ((continuous_rho2.tendsto ps).comp tP) tρ
  have hρpos : 0 < rho2 ps := hρs ▸ Real.exp_pos _
  have hXps : kX ps = Xs := tendsto_nhds_unique ((kX_continuousAt hρpos).tendsto.comp tP) tX
  refine ⟨ps, ⟨hρpos, ?_⟩, tP⟩
  show -1 < kX ps ^ 2 - ps 0 ^ 2
  have h0 : ps 0 = Ts := rfl
  rw [hXps, h0]
  exact hws

/-! ## Time reversal -/

/-- `(T, y) ↦ (−T, y)`. -/
def R (p : V) : V := Function.update p 0 (-p 0)

@[simp] theorem R_zero (p : V) : R p 0 = -p 0 := by simp [R]

@[simp] theorem R_succ (p : V) (i : Fin 3) : R p i.succ = p i.succ := by
  simp [R]

theorem rho2_R (p : V) : rho2 (R p) = rho2 p := by
  simp [rho2, R]

theorem kX_R (p : V) : kX (R p) = kX p := by simp [kX, rho2_R]

theorem kw_R (p : V) : kw (R p) = kw p := by simp [kw, kX_R]

theorem G_R (p : V) : G (R p) = G p := by simp [G, kF, kr, rho2_R, kw_R]

theorem R_R (p : V) : R (R p) = p := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp
  · simp [R, hj]

theorem R_mem {p : V} (hp : p ∈ dom) : R p ∈ dom := by
  refine ⟨?_, ?_⟩
  · rw [rho2_R]; exact hp.1
  · rw [kw_R]; exact hp.2

theorem continuous_R : Continuous R :=
  continuous_id.update 0 (continuous_apply 0).neg

theorem conv_past (P : ℝ → V) (hdom : ∀ t, P t ∈ dom) (hT0 : ∀ t, 0 ≤ P t 0)
    (hU : Monotone (fun t => P t 0 - kX (P t))) (hV : Monotone (fun t => P t 0 + kX (P t)))
    (hA : ∀ k t₁ : ℝ, (∀ t, t ≤ t₁ → k ^ 2 * G (P t) < 1) → ∀ i : Fin 3,
      MonotoneOn (fun t => P t 0 + k * P t i.succ) (Iic t₁)) :
    ∃ p ∈ dom, Tendsto P atBot (𝓝 p) := by
  obtain ⟨q, hq, hT⟩ := conv_future (fun t => R (P (-t))) (fun t => R_mem (hdom _))
    (fun t => by simp only [R_zero]; linarith [hT0 (-t)])
    (fun s t hst => by
      have := hV (neg_le_neg hst)
      simp only [R_zero, kX_R] at this ⊢
      linarith)
    (fun s t hst => by
      have := hU (neg_le_neg hst)
      simp only [R_zero, kX_R] at this ⊢
      linarith)
    (fun k t₀ hk i => by
      have hk' : ∀ t, t ≤ -t₀ → (-k) ^ 2 * G (P t) < 1 := fun t ht => by
        have := hk (-t) (by linarith)
        rw [G_R, neg_neg] at this
        simpa using this
      have m := hA (-k) (-t₀) hk' i
      intro s hs t ht hst
      have := m (Set.mem_Iic.mpr (neg_le_neg ht)) (Set.mem_Iic.mpr (neg_le_neg hs))
        (neg_le_neg hst)
      simp only [R_zero, R_succ] at this ⊢
      linarith)
  refine ⟨R q, R_mem hq, ?_⟩
  have := (continuous_R.tendsto q).comp (hT.comp tendsto_neg_atBot_atTop)
  refine this.congr fun t => ?_
  simp [R_R]

/-! ## The slice `T = 0` is a timelike Cauchy set -/

theorem kruskal_timelikeCauchy : kruskal.TimelikeCauchy W0 C0 := by
  intro f hf hbot htop
  have hdom : ∀ t, (f t).1 ∈ dom := fun t => mem_dom (f t)
  have hT : StrictMono (fun t => (f t).1 0) :=
    strictMonoOn_univ.mp (curve_mono good_T hf ordConnected_univ (fun _ _ => trivial))
  have hU : Monotone (fun t => (f t).1 0 - kX (f t).1) := by
    have := strictMonoOn_univ.mp
      (curve_mono (good_X (-1) (by norm_num)) hf ordConnected_univ (fun _ _ => trivial))
    intro s t hst
    have := this.monotone hst
    simp only at this ⊢
    linarith
  have hV : Monotone (fun t => (f t).1 0 + kX (f t).1) := by
    have := strictMonoOn_univ.mp
      (curve_mono (good_X 1 (by norm_num)) hf ordConnected_univ (fun _ _ => trivial))
    intro s t hst
    have := this.monotone hst
    simp only at this ⊢
    linarith
  have hA : ∀ (S : Set ℝ), S.OrdConnected → ∀ k : ℝ, (∀ t ∈ S, k ^ 2 * G (f t).1 < 1) →
      ∀ i : Fin 3, MonotoneOn (fun t => (f t).1 0 + k * (f t).1 i.succ) S :=
    fun S hS k hk i => (curve_mono (good_A k i) hf hS hk).monotoneOn
  have hpos : ∃ t, 0 < (f t).1 0 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    obtain ⟨p, hp, ht⟩ := conv_future (fun t => (f t).1) hdom h hU hV
      (fun k t₀ hk i => hA (Ici t₀) ordConnected_Ici k hk i)
    exact htop ⟨p, hp⟩ (tendsto_subtype_rng.mpr ht)
  have hneg : ∃ t, (f t).1 0 < 0 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    obtain ⟨p, hp, ht⟩ := conv_past (fun t => (f t).1) hdom h hU hV
      (fun k t₁ hk i => hA (Iic t₁) ordConnected_Iic k hk i)
    exact hbot ⟨p, hp⟩ (tendsto_subtype_rng.mpr ht)
  obtain ⟨tb, htb⟩ := hpos
  obtain ⟨ta, hta⟩ := hneg
  have hab : ta ≤ tb := (hT.lt_iff_lt.mp (hta.trans htb)).le
  have hcont : Continuous fun t => (f t).1 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp hf.1)
  obtain ⟨t, -, ht0⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hta.le, htb.le⟩
  refine ⟨t, ht0, fun s hs => hT.injective ?_⟩
  have hs' : (f s).1 0 = 0 := hs
  show (f s).1 0 = (f t).1 0
  rw [hs']
  exact ht0.symm

/-! ## The slice is noncompact -/

instance C0_noncompact : NoncompactSpace C0 := by
  rw [← not_compactSpace_iff]
  intro hc
  have hK : IsCompact (range fun x : C0 => (x.1 : KM).1) :=
    isCompact_range (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨Rr, hR⟩ := hK.isBounded.exists_norm_le
  set a : ℝ := max Rr 1 + 1 with ha
  have ha0 : 0 < a := by have := le_max_right Rr 1; linarith
  let q : V := fun i => if i = 1 then a else 0
  have hq1 : q 1 = a := by simp [q]
  have hq0 : q 0 = 0 := by simp [q]
  have hρ : rho2 q = a ^ 2 := by simp [rho2, q]
  have hq : q ∈ dom := by
    refine ⟨by rw [hρ]; positivity, ?_⟩
    show -1 < kX q ^ 2 - q 0 ^ 2
    rw [hq0]
    nlinarith [sq_nonneg (kX q)]
  have hmem : (⟨q, hq⟩ : KM) ∈ C0 := hq0
  have h1 := hR _ ⟨⟨⟨q, hq⟩, hmem⟩, rfl⟩
  have h2 : ‖q 1‖ ≤ ‖q‖ := norm_le_pi_norm q 1
  rw [hq1, Real.norm_eq_abs, abs_of_pos ha0] at h2
  have : Rr < a := by have := le_max_left Rr 1; linarith
  simp only at h1
  linarith

end PseudoRiemannian.Penrose.KruskalWitness
