import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCausalVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # An integrating factor for the causal first variation -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)

private theorem arc_primitive {a b : ℝ} (hab : a < b) {Q : ℝ → ℝ}
    (hq : ContinuousOn Q (Icc a b)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ F a = 0 ∧ F b = (∫ t in a..b, Q t) ∧
      ∀ t ∈ Icc a b, HasDerivAt F (Q t) t := by
  let R (t : ℝ) := Q (max a (min b t))
  have hc : Continuous R :=
    hq.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun t => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩)
  have he : EqOn R Q (Icc a b) := fun t ht => by
    simp only [R,min_eq_right ht.2,max_eq_right ht.1]
  let F (t : ℝ) := ∫ s in a..t, R s
  have hd (t : ℝ) : HasDerivAt F (R t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨F,contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
    hc.congr fun t => (hd t).deriv.symm⟩,by simp [F],?_,?_⟩
  · exact intervalIntegral.integral_congr (by rw [uIcc_of_le hab.le]; exact he)
  · intro t ht
    rw [← he ht]
    exact hd t

private theorem arc_mean_correction {a b : ℝ} (hab : a < b) {Q : ℝ → ℝ}
    (hq : ContinuousOn Q (Icc a b)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ f a = 0 ∧ f b = 0 ∧
      ∀ t ∈ Icc a b, Q t + deriv f t = (∫ s in a..b, Q s) / (b-a) := by
  obtain ⟨F,hF,ha,hb,hd⟩ := arc_primitive hab hq
  let m := (∫ s in a..b, Q s) / (b-a)
  refine ⟨fun t => m * (t-a) - F t,
    ((contDiff_const (c := m)).mul (contDiff_id.sub (contDiff_const (c := a)))).sub hF,
    by simp [ha],by
      change m * (b-a) - F b = 0
      rw [hb]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (sub_pos.mpr hab).ne'),?_⟩
  intro t ht
  have hd' : HasDerivAt (fun t => m * (t-a) - F t) (m * 1 - Q t) t :=
    (((hasDerivAt_id' t).sub_const a).const_mul m).sub (hd t ht)
  rw [hd'.deriv]
  change Q t + (m * 1 - Q t) = m
  ring

/-- The weak scalar equation forces the momentum to agree on the entire
interval with a C¹ primitive of the position coefficient. -/
theorem arc_momentum_primitive {a b : ℝ} (hab : a < b) {P B : ℝ → ℝ}
    (hp : ContinuousOn P (Icc a b)) (hb : ContinuousOn B (Icc a b))
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → f a = 0 → f b = 0 →
      (∫ t in a..b, B t * f t + P t * deriv f t) = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ EqOn P G (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt G (B t) t := by
  obtain ⟨F,hF,_,_,hd⟩ := arc_primitive hab hb
  obtain ⟨f,hf,ha,hb',he⟩ := arc_mean_correction hab (hp.sub hF.continuous.continuousOn)
  let m := (∫ t in a..b, P t - F t) / (b-a)
  let G (t : ℝ) := F t + m
  have hG : ContDiff ℝ 1 G := hF.add (contDiff_const (c := m))
  have hg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt G (B t) t := (hd t ht).add_const m
  refine ⟨G,hG,?_,hg⟩
  have hdf : ContinuousOn (deriv f) (Icc a b) :=
    (contDiff_one_iff_deriv.mp hf).2.continuousOn
  have hL : ContinuousOn (fun t => B t * f t + P t * deriv f t) (Icc a b) :=
    (hb.mul hf.continuous.continuousOn).add (hp.mul hdf)
  have hR : ContinuousOn (fun t => B t * f t + G t * deriv f t) (Icc a b) :=
    (hb.mul hf.continuous.continuousOn).add (hG.continuous.continuousOn.mul hdf)
  have hzero : (∫ t in a..b, B t * f t + G t * deriv f t) = 0 := by
    have hder (t : ℝ) (ht : t ∈ uIcc a b) :
        HasDerivAt (fun s => G s * f s) (B t * f t + G t * deriv f t) t := by
      rw [uIcc_of_le hab.le] at ht
      exact (hg t ht).mul (hf.differentiable (by norm_num) t).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hR.intervalIntegrable_of_Icc hab.le)]
    simp [ha,hb']
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) : deriv f t = G t - P t := by
    have ht' : P t - F t + deriv f t = m := he t ht
    unfold G
    linarith
  intro r hr
  by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab hL hR (fun t ht => by
      rw [hdiff t ⟨ht.1.le,ht.2⟩]
      nlinarith [sq_nonneg (G t - P t)]) ⟨r,hr,by
        rw [hdiff r hr]
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))]⟩
  rw [h f hf ha hb',hzero] at hlt
  exact lt_irrefl _ hlt

/-- Redistribution of the first variation by an endpoint-fixing scalar
correction, in the presence of both a velocity and a position coefficient. -/
theorem arc_weight {a b : ℝ} (hab : a < b) {P B : ℝ → ℝ}
    (hp : ContinuousOn P (Icc a b)) (hb : ContinuousOn B (Icc a b))
    (hn : ∀ t ∈ Icc a b, P t < 0) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < ρ t) ∧
      ∀ Q : ℝ → ℝ, ContinuousOn Q (Icc a b) →
        ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ f a = 0 ∧ f b = 0 ∧
          ∀ t ∈ Icc a b, ρ t * (Q t + f t * B t + deriv f t * P t) =
            (∫ s in a..b, ρ s * Q s) / (b-a) := by
  obtain ⟨F,hF,_,_,hd⟩ := arc_primitive hab (hb.div hp (fun t ht => (hn t ht).ne))
  let ρ (t : ℝ) := -(Real.exp (F t) / P t)
  have hρ : ContinuousOn ρ (Icc a b) :=
    (hF.continuous.continuousOn.rexp.div hp (fun t ht => (hn t ht).ne)).neg
  refine ⟨ρ,hρ,fun t ht => neg_pos.mpr (div_neg_of_pos_of_neg (Real.exp_pos _) (hn t ht)),?_⟩
  intro Q hq
  obtain ⟨k,hk,ha,hb',he⟩ := arc_mean_correction hab (hρ.mul hq)
  refine ⟨fun t => -(k t / Real.exp (F t)), (hk.div hF.exp (fun t => Real.exp_ne_zero _)).neg,
    by simp [ha],by simp [hb'],?_⟩
  intro t ht
  have hkd := (hk.differentiable (by norm_num) t).hasDerivAt
  have hd' : HasDerivAt (fun t => -(k t / Real.exp (F t)))
      (-((deriv k t * Real.exp (F t) - k t * (Real.exp (F t) * (B t / P t))) /
        Real.exp (F t) ^ 2)) t := (hkd.div (hd t ht).exp (Real.exp_ne_zero _)).neg
  have hem : ρ t * Q t + deriv k t = (∫ s in a..b, ρ s * Q s) / (b-a) := he t ht
  rw [hd'.deriv,← hem]
  unfold ρ
  have hne := (hn t ht).ne
  have hpos := Real.exp_ne_zero (F t)
  field_simp
  ring

/-- A single positive weight works simultaneously for every endpoint-fixing
test field. The direction T need only pair negatively with the velocity
coefficient on this chart interval. -/
theorem arc_weighted_stationarity {a b : ℝ} (hab : a < b)
    {D : ℝ → (V × V →L[ℝ] ℝ)} (hd : ContinuousOn D (Icc a b)) {T : V}
    (hn : ∀ t ∈ Icc a b, D t (0,T) < 0)
    (h : ∀ w : ℝ → V, ContDiff ℝ 1 w → w a = 0 → w b = 0 →
       ∃ t ∈ Icc a b, 0 ≤ D t (arcJet w t)) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < ρ t) ∧
      ∀ w : ℝ → V, ContDiff ℝ 1 w → w a = 0 → w b = 0 →
        (∫ t in a..b, ρ t * D t (arcJet w t)) = 0 := by
  obtain ⟨ρ,hρ,hp,hcorr⟩ := arc_weight hab
    (hd.clm_apply (continuousOn_const (c := ((0,T) : V × V))))
    (hd.clm_apply (continuousOn_const (c := ((T,0) : V × V)))) hn
  have hnonneg (w : ℝ → V) (hw : ContDiff ℝ 1 w) (ha : w a = 0) (hb : w b = 0) :
      0 ≤ ∫ t in a..b, ρ t * D t (arcJet w t) := by
    have hjet : ContinuousOn (arcJet w) (Icc a b) :=
      fun _ _ => (arcJet_continuousAt hw.contDiffAt).continuousWithinAt
    obtain ⟨f,hf,hfa,hfb,he⟩ := hcorr _ (hd.clm_apply hjet)
    obtain ⟨t,ht,ht'⟩ := h (fun t => w t + f t • T)
      (hw.add (hf.smul (contDiff_const (c := T)))) (by simp [ha,hfa]) (by simp [hb,hfb])
    have hde : arcJet (fun t => w t + f t • T) t =
        arcJet w t + f t • ((T,0) : V × V) + deriv f t • ((0,T) : V × V) := by
      apply Prod.ext
      · simp [arcJet]
      · have hwd := (hw.differentiable (by norm_num) t).hasDerivAt
        have hfd := (hf.differentiable (by norm_num) t).hasDerivAt
        have hd' : HasDerivAt (fun t => w t + f t • T) (deriv w t + deriv f t • T) t :=
          hwd.add (hfd.smul_const T)
        simpa [arcJet] using hd'.deriv
    rw [hde,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht'
    have hm := mul_nonneg (hp t ht).le ht'
    rw [he t ht] at hm
    by_contra! hlt
    exact (div_neg_of_neg_of_pos hlt (sub_pos.mpr hab)).not_ge hm
  refine ⟨ρ,hρ,hp,fun w hw ha hb => le_antisymm ?_ (hnonneg w hw ha hb)⟩
  have hneg := hnonneg (fun t => -w t) hw.neg (by simp [ha]) (by simp [hb])
  have he (t : ℝ) : arcJet (fun t => -w t) t = -arcJet w t :=
    Prod.ext rfl ((hw.differentiable (by norm_num) t).hasDerivAt.neg.deriv)
  simp only [he,map_neg,mul_neg,intervalIntegral.integral_neg,neg_nonneg] at hneg
  exact hneg

theorem chartEnergy_vertical {g : MetricField 4} (hg : g.IsSmooth 2)
    {x v : V} (hx : x ∈ g.domain) (T : V) :
    fderiv ℝ (chartEnergy g) (x,v) (0,T) = 2 * g.inner x T v := by
  have hf := ((chartEnergy_smooth hg (z := (x,v)) hx).differentiableAt
    (by norm_num)).hasFDerivAt
  have hv : HasDerivAt (fun u : ℝ => v + u • T) T 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const T).const_add v)
  have he : HasDerivAt (fun u : ℝ => (x,v + u • T)) (0,T) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk hv
  have hf' : HasFDerivAt (chartEnergy g) (fderiv ℝ (chartEnergy g) (x,v))
      (x,v + (0:ℝ) • T) := by simpa using hf
  apply (hf'.comp_hasDerivAt 0 he).unique
  have h : HasDerivAt (fun u : ℝ =>
      (g.inner x v v + u * g.inner x v T) + u * (g.inner x T v + u * g.inner x T T))
      (2 * g.inner x T v) 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (g.inner x v T)).const_add (g.inner x v v)).add
      ((hasDerivAt_id' 0).mul (((hasDerivAt_id' (0:ℝ)).mul_const
        (g.inner x T T)).const_add (g.inner x T v))) using 1
    rw [g.inner_symm hx v T]
    ring
  convert h using 1
  ext u
  change g.inner x (fun i => v i + u * T i) (fun i => v i + u * T i) = _
  rw [g.inner_add_left, g.inner_add_right, g.inner_smul_left,
    g.inner_add_right, g.inner_smul_right, g.inner_smul_right]

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

theorem arc_energy_continuous {γ : ℝ → M} {r : ℝ} (ha : A.FutureCausalAt γ r)
    {i : ι} (hi : γ r ∈ (A.coord i).source) :
    ContinuousAt (fun t => fderiv ℝ (chartEnergy (A.atlas.chart i))
      (arcJet (A.coord i ∘ γ) t)) r := by
  have h := chartEnergy_smooth (A.atlas.smooth_chart i)
    (z := arcJet (A.coord i ∘ γ) r) (A.coord_mem_domain hi)
  exact (h.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.comp
    (arcJet_continuousAt (ha.2 i hi).1)

/-- A constant coordinate direction with the required sign exists locally
at every point, including endpoints. -/
theorem arc_energy_negative_direction {γ : ℝ → M} {r : ℝ} (ha : A.FutureCausalAt γ r)
    {i : ι} (hi : γ r ∈ (A.coord i).source) :
    ∃ T : V, ∀ᶠ t in 𝓝 r, fderiv ℝ (chartEnergy (A.atlas.chart i))
      (arcJet (A.coord i ∘ γ) t) (0,T) < 0 := by
  let T : V := fun μ => (A.coframe i).frame (A.coord i (γ r)) μ 0
  refine ⟨T,?_⟩
  have h := (A.arc_energy_continuous ha hi).clm_apply
    (continuousAt_const (y := ((0,T) : V × V)))
  apply h.eventually_lt (continuousAt_const (y := (0:ℝ)))
  change fderiv ℝ (chartEnergy (A.atlas.chart i))
    (A.coord i (γ r),deriv (A.coord i ∘ γ) r) (0,T) < 0
  rw [chartEnergy_vertical (A.atlas.smooth_chart i) (A.coord_mem_domain hi)]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (((A.coframe i).isFutureDirected_iff_inner_frame_zero_neg
      (A.coord_mem_domain hi) _).mp (ha.2 i hi).2.2)

/-- The chart Euler–Lagrange equation in weak form, with a continuous positive
weight, on any sufficiently short subinterval of an achronal causal arc. -/
theorem causal_arc_weighted_first_variation (ht : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t)
    (hn : ¬Relation.TransGen A.TimelikeStep (γ a) (γ b))
    {i : ι} (hi : MapsTo γ (Icc a b) (A.coord i).source)
    {T : V} (hT : ∀ t ∈ Icc a b, fderiv ℝ (chartEnergy (A.atlas.chart i))
      (arcJet (A.coord i ∘ γ) t) (0,T) < 0) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < ρ t) ∧
      ∀ w : ℝ → V, ContDiff ℝ 1 w → w a = 0 → w b = 0 →
        (∫ t in a..b, ρ t * fderiv ℝ (chartEnergy (A.atlas.chart i))
          (arcJet (A.coord i ∘ γ) t) (arcJet w t)) = 0 :=
  arc_weighted_stationarity (D := fun t => fderiv ℝ (chartEnergy (A.atlas.chart i))
    (arcJet (A.coord i ∘ γ) t)) hab
    (fun t h => (A.arc_energy_continuous (ha t h) (hi h)).continuousWithinAt) hT
    (fun _ hw hwa hwb => A.causal_arc_first_variation ht hc hab ha hn hi
      (fun _ _ => hw.contDiffAt) hwa hwb)

/-- Testing in each constant coordinate direction gives a C¹ representative
of the weighted momentum, with the pointwise Euler–Lagrange derivative. -/
theorem arc_weighted_momentum {a b : ℝ} (hab : a < b)
    {D : ℝ → (V × V →L[ℝ] ℝ)} (hd : ContinuousOn D (Icc a b))
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc a b))
    (h : ∀ w : ℝ → V, ContDiff ℝ 1 w → w a = 0 → w b = 0 →
        (∫ t in a..b, ρ t * D t (arcJet w t)) = 0) (X : V) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ EqOn (fun t => ρ t * D t (0,X)) G (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt G (ρ t * D t (X,0)) t := by
  apply arc_momentum_primitive hab
    (hρ.mul (hd.clm_apply (continuousOn_const (c := ((0,X) : V × V)))))
    (hρ.mul (hd.clm_apply (continuousOn_const (c := ((X,0) : V × V)))))
  intro f hf ha hb
  have htest := h (fun t => f t • X) (hf.smul (contDiff_const (c := X)))
    (by simp [ha]) (by simp [hb])
  rw [← htest]
  apply intervalIntegral.integral_congr
  intro t _
  have he : arcJet (fun t => f t • X) t =
      f t • ((X,0) : V × V) + deriv f t • ((0,X) : V × V) := by
    apply Prod.ext
    · simp [arcJet]
    · simpa [arcJet] using ((hf.differentiable (by norm_num) t).hasDerivAt.smul_const X).deriv
  change ρ t * D t (X,0) * f t + ρ t * D t (0,X) * deriv f t =
    ρ t * D t (arcJet (fun t => f t • X) t)
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

/-- The pointwise weighted Euler–Lagrange equation for the chart energy.
The momentum itself admits a C¹ extension across both endpoints even
though the given parametrization need only be C¹. -/
theorem causal_arc_momentum (ht : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t)
    (hn : ¬Relation.TransGen A.TimelikeStep (γ a) (γ b))
    {i : ι} (hi : MapsTo γ (Icc a b) (A.coord i).source)
    {T : V} (hT : ∀ t ∈ Icc a b, fderiv ℝ (chartEnergy (A.atlas.chart i))
      (arcJet (A.coord i ∘ γ) t) (0,T) < 0) :
    let D := fun t => fderiv ℝ (chartEnergy (A.atlas.chart i)) (arcJet (A.coord i ∘ γ) t)
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < ρ t) ∧
      ∀ X : V, ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ EqOn (fun t => ρ t * D t (0,X)) G (Icc a b) ∧
        ∀ t ∈ Icc a b, HasDerivAt G (ρ t * D t (X,0)) t := by
  intro D
  obtain ⟨ρ,hρ,hp,hw⟩ := A.causal_arc_weighted_first_variation ht hc hab ha hn hi hT
  have hd : ContinuousOn D (Icc a b) :=
    fun t h => (A.arc_energy_continuous (ha t h) (hi h)).continuousWithinAt
  exact ⟨ρ,hρ,hp,arc_weighted_momentum hab hd hρ hw⟩

/-- A local chart criterion for equality of causal reachability. The remaining
replacement needs only the weighted Euler–Lagrange equation and pointwise
nullity. No graph closedness or causal convexity is required. -/
theorem curveReaches_iff_of_momentum_replacement (ht : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe)
    (hl : ∀ i (γ : ℝ → M) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (A.coord i).source →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) →
      (∀ t ∈ Icc a b, (A.atlas.chart i).IsNull (A.coord i (γ t)) (deriv (A.coord i ∘ γ) t)) →
      let D := fun t => fderiv ℝ (chartEnergy (A.atlas.chart i)) (arcJet (A.coord i ∘ γ) t)
      ∀ ρ : ℝ → ℝ, ContinuousOn ρ (Icc a b) → (∀ t ∈ Icc a b, 0 < ρ t) →
        (∀ X : V, ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ EqOn (fun t => ρ t * D t (0,X)) G (Icc a b) ∧
          ∀ t ∈ Icc a b, HasDerivAt G (ρ t * D t (X,0)) t) → A.Reaches (γ a) (γ b))
    {p q : M} : A.CurveReaches p q ↔ A.Reaches p q := by
  apply A.curveReaches_iff_of_achronal_null_replacement ht hc
    (U := fun _ : Unit => univ) (fun _ => isOpen_univ) (fun _ => ⟨(),mem_univ _⟩)
  intro _ γ a b hab _ ha hn hnul
  let U (j : ι × V) := interior {t | γ t ∈ (A.coord j.1).source ∧
    fderiv ℝ (chartEnergy (A.atlas.chart j.1)) (arcJet (A.coord j.1 ∘ γ) t) (0,j.2) < 0}
  have hcov (r : ℝ) (hr : r ∈ Icc a b) : ∃ j, r ∈ U j := by
    obtain ⟨i,hi⟩ := A.cover (γ r)
    obtain ⟨T,hT⟩ := A.arc_energy_negative_direction (ha r hr) hi
    have he : ∀ᶠ t in 𝓝 r, γ t ∈ (A.coord i).source :=
      (ha r hr).1 ((A.coord i).open_source.mem_nhds hi)
    exact ⟨(i,T),mem_interior_iff_mem_nhds.mpr (he.and hT)⟩
  refine along_open_cover (U := U) (fun _ => isOpen_interior) hab.le
    (γ := id) continuousOn_id hcov (D := {t | A.Reaches (γ a) (γ t)}) (.refl) ?_
  rintro ⟨i,T⟩ u hu v hv hm hprev
  rcases hv.1.eq_or_lt with rfl|huv
  · exact hprev
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hi : MapsTo γ (Icc u v) (A.coord i).source := fun _ h => (interior_subset (hm h)).1
  have hT : ∀ t ∈ Icc u v, fderiv ℝ (chartEnergy (A.atlas.chart i))
      (arcJet (A.coord i ∘ γ) t) (0,T) < 0 := fun _ h => (interior_subset (hm h)).2
  have hca (t : ℝ) (h : t ∈ Icc u v) := ha t (hsub h)
  obtain ⟨ρ,hρ,hp,hG⟩ := A.causal_arc_momentum ht hc huv hca
    (hn u hu v ⟨hu.1.trans hv.1,hv.2⟩) hi hT
  exact Relation.ReflTransGen.trans hprev (hl i γ u v huv hi hca
    (fun t h => hnul t (hsub h) i (hi h)) ρ hρ hp hG)

end
end PseudoRiemannian.Penrose.SpacetimeAtlas
