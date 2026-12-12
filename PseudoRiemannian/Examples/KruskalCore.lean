import PseudoRiemannian.Penrose
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Kruskal spacetime as an open subset of ℝ⁴

Units `2m = 1`. Points are `p = (T, y¹, y², y³)` with `y ≠ 0`; the Kruskal
coordinate is `X = log |y|`, and the round two-sphere direction is `y / |y|`.
With `w = X² − T²` the areal radius `r = rK w` solves `(r − 1) eʳ = w`.
The metric is
  `g = F (−dT² + dX²) + r² dΩ²`,  `F = 4 e^{−r} / r`,
written in the Cartesian coordinates `(T, y)`:
  `g(a,b) = −F a⁰b⁰ + (r²/ρ²) (a·b)ₛ + ((F − r²)/ρ⁴) (y·a)(y·b)`,  `ρ² = |y|²`.
The domain is `ρ² > 0 ∧ w > −1`, i.e. `T² − X² < 1`.

Adapted from the AI-assisted referee's Kruskal witness. The Cauchy,
trapping and curvature proofs are separate modules. See `KruskalWitness`
for their application to both Penrose comparisons.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.KruskalWitness

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] ℝ)

/-! ## The areal radius -/

/-- `kf r = (r − 1) eʳ`, strictly increasing from `−1` on `(0, ∞)`. -/
def kf (r : ℝ) : ℝ := (r - 1) * Real.exp r

/-- The inverse of `kf : (0,∞) → (−1,∞)` (junk outside `(−1,∞)`). -/
def rK (w : ℝ) : ℝ := Function.invFunOn kf (Ioi 0) w

theorem kf_hasDerivAt (r : ℝ) : HasDerivAt kf (r * Real.exp r) r := by
  have h := ((hasDerivAt_id r).sub_const 1).mul (Real.hasDerivAt_exp r)
  have e : kf = fun x => (id x - 1) * Real.exp x := rfl
  rw [e]
  convert h using 1
  simp only [id]; ring

theorem kf_continuous : Continuous kf := by
  unfold kf; fun_prop

theorem kf_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n kf := by
  unfold kf
  exact (contDiff_id.sub contDiff_const).mul Real.contDiff_exp

theorem kf_strictMonoOn : StrictMonoOn kf (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) kf_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(kf_hasDerivAt x).deriv]
  exact mul_pos hx (Real.exp_pos x)

theorem kf_zero : kf 0 = -1 := by simp [kf]

theorem kf_surj {w : ℝ} (hw : -1 < w) : ∃ r ∈ Ioi (0 : ℝ), kf r = w := by
  set R := |w| + 2
  have hR : 0 ≤ R := by positivity
  have hkR : w ≤ kf R := by
    have h1 : R + 1 ≤ Real.exp R := Real.add_one_le_exp R
    have h2 : 0 ≤ R - 1 := by have := abs_nonneg w; linarith
    have h3 : (R - 1) * (R + 1) ≤ kf R := mul_le_mul_of_nonneg_left h1 h2
    have h4 : w ≤ |w| := le_abs_self w
    have h5 : 0 ≤ |w| := abs_nonneg w
    nlinarith
  obtain ⟨r, hr, hkr⟩ := intermediate_value_Icc hR kf_continuous.continuousOn
    ⟨by rw [kf_zero]; exact hw.le, hkR⟩
  refine ⟨r, ?_, hkr⟩
  rcases hr.1.lt_or_eq with h | h
  · exact h
  · subst h; rw [kf_zero] at hkr; linarith

theorem rK_pos {w : ℝ} (hw : -1 < w) : 0 < rK w :=
  Function.invFunOn_mem (kf_surj hw)

theorem kf_rK {w : ℝ} (hw : -1 < w) : kf (rK w) = w :=
  Function.invFunOn_eq (kf_surj hw)

theorem kf_gt {r : ℝ} (hr : 0 < r) : -1 < kf r := by
  rw [← kf_zero]; exact kf_strictMonoOn (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

theorem rK_kf {r : ℝ} (hr : 0 < r) : rK (kf r) = r := by
  have h := kf_rK (kf_gt hr)
  have hp := rK_pos (kf_gt hr)
  exact kf_strictMonoOn.injOn hp.le hr.le h

theorem rK_strictMonoOn : StrictMonoOn rK (Ioi (-1)) := by
  intro a ha b hb hab
  have h1 := kf_rK (w := a) ha
  have h2 := kf_rK (w := b) hb
  by_contra h
  push Not at h
  have := kf_strictMonoOn.monotoneOn (rK_pos (w := b) hb).le
    (rK_pos (w := a) ha).le h
  rw [h1, h2] at this
  linarith

theorem rK_image : rK '' Ioi (-1) = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩; exact rK_pos hw
  · intro hr; exact ⟨kf r, kf_gt hr, rK_kf hr⟩

theorem rK_continuousOn : ContinuousOn rK (Ioi (-1)) := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  apply rK_strictMonoOn.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hw)
  rw [rK_image]
  exact isOpen_Ioi.mem_nhds (rK_pos hw)

/-- `kf` as an open partial homeomorphism `(0,∞) → (−1,∞)` with inverse `rK`. -/
def kfPH : OpenPartialHomeomorph ℝ ℝ where
  toFun := kf
  invFun := rK
  source := Ioi 0
  target := Ioi (-1)
  map_source' _ hr := kf_gt hr
  map_target' _ hw := rK_pos hw
  left_inv' _ hr := rK_kf hr
  right_inv' _ hw := kf_rK hw
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := kf_continuous.continuousOn
  continuousOn_invFun := rK_continuousOn

theorem rK_contDiffOn : ContDiffOn ℝ ⊤ rK (Ioi (-1)) := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  have hpos := rK_pos hw
  exact kfPH.contDiffAt_symm_deriv (f₀' := rK w * Real.exp (rK w))
    (mul_pos hpos (Real.exp_pos _)).ne' hw (kf_hasDerivAt _) kf_contDiff.contDiffAt

theorem rK_hasDerivAt {w : ℝ} (hw : -1 < w) :
    HasDerivAt rK (Real.exp (- rK w) / rK w) w := by
  have hpos := rK_pos hw
  have h := HasDerivAt.of_local_left_inverse (rK_continuousOn.continuousAt (isOpen_Ioi.mem_nhds (show w ∈ Ioi (-1) from hw)))
    (kf_hasDerivAt (rK w)) (mul_pos hpos (Real.exp_pos _)).ne'
    (by
      filter_upwards [isOpen_Ioi.mem_nhds (show w ∈ Ioi (-1) from hw)] with y hy
      exact kf_rK hy)
  convert h using 1
  rw [Real.exp_neg]
  field_simp

/-! ## Coordinates -/

/-- `ρ² = |y|²`. -/
def rho2 (p : V) : ℝ := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

/-- Kruskal `X = log |y| = ½ log ρ²`. -/
def kX (p : V) : ℝ := Real.log (rho2 p) / 2

/-- `w = X² − T²`. -/
def kw (p : V) : ℝ := kX p ^ 2 - p 0 ^ 2

/-- Areal radius at `p`. -/
def kr (p : V) : ℝ := rK (kw p)

/-- Conformal factor `F = 4 e^{−r} / r`. -/
def kF (p : V) : ℝ := 4 * Real.exp (- kr p) / kr p

/-- The Kruskal domain: `y ≠ 0` and `T² − X² < 1`. -/
def dom : Set V := {p | 0 < rho2 p ∧ -1 < kw p}

/-! ### Smoothness of the coefficients -/

theorem coord_contDiff {n : WithTop ℕ∞} (i : Fin 4) : ContDiff ℝ n (fun p : V => p i) :=
  contDiff_apply ℝ (fun _ => ℝ) i

theorem rho2_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n rho2 := by
  unfold rho2
  exact (((coord_contDiff 1).pow 2).add ((coord_contDiff 2).pow 2)).add ((coord_contDiff 3).pow 2)

theorem kw_contDiffAt {n : WithTop ℕ∞} {p : V} (hp : 0 < rho2 p) : ContDiffAt ℝ n kw p := by
  have hl : ContDiffAt ℝ n (fun q => Real.log (rho2 q)) p := rho2_contDiff.contDiffAt.log hp.ne'
  exact ((hl.div_const 2).pow 2).sub ((coord_contDiff 0).contDiffAt.pow 2)

theorem kr_contDiffAt {p : V} (hp : p ∈ dom) : ContDiffAt ℝ 4 kr p := by
  have hr : ContDiffAt ℝ 4 rK (kw p) :=
    (rK_contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds (show kw p ∈ Ioi (-1) from hp.2))).of_le
      le_top
  exact hr.comp p (kw_contDiffAt hp.1)

theorem kr_pos' {p : V} (hp : p ∈ dom) : 0 < kr p := rK_pos hp.2

theorem kF_contDiffAt {p : V} (hp : p ∈ dom) : ContDiffAt ℝ 4 kF p := by
  have h1 : ContDiffAt ℝ 4 (fun q => Real.exp (- kr q)) p :=
    Real.contDiff_exp.contDiffAt.comp p (kr_contDiffAt hp).neg
  exact (contDiffAt_const.mul h1).div (kr_contDiffAt hp) (kr_pos' hp).ne'

/-! ## The domain is open -/

theorem isOpen_dom : IsOpen dom := by
  have h1 : IsOpen {p : V | 0 < rho2 p} :=
    isOpen_lt continuous_const (rho2_contDiff (n := 0)).continuous
  have hc : ContinuousOn kw {p | 0 < rho2 p} := fun p hp =>
    (kw_contDiffAt (n := 0) hp).continuousAt.continuousWithinAt
  show IsOpen ({p | 0 < rho2 p} ∩ kw ⁻¹' Ioi (-1))
  exact hc.isOpen_inter_preimage h1 isOpen_Ioi

/-- The Kruskal manifold as an open subset of ℝ⁴. -/
def KOpens : TopologicalSpace.Opens V := ⟨dom, isOpen_dom⟩

/-- The Kruskal spacetime manifold. Its charted-space and manifold structure
are Mathlib's instances for open subsets of the model space. -/
abbrev KM : Type := KOpens

/-! ## KM is preconnected -/

theorem kw_nonneg_of_T0 {p : V} (h : p 0 = 0) : 0 ≤ kw p := by
  simp [kw, h]; positivity

/-- Open half-slab pieces of the slice `{T = 0}`. -/
def P (i : Fin 4) (σ : ℝ) : Set V := {p | p 0 = 0 ∧ 0 < σ * p i}

theorem P_convex (i : Fin 4) (σ : ℝ) : Convex ℝ (P i σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨by simp [hx.1, hy.1], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : σ * (a * x i + b * y i) = a * (σ * x i) + b * (σ * y i) := by ring
  rw [e]
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this
    linarith [hy.2]
  · have := mul_pos h hx.2
    have := mul_nonneg hb hy.2.le
    linarith

theorem P_sub {i : Fin 4} (hi : i ≠ 0) (σ : ℝ) : P i σ ⊆ dom := by
  intro p hp
  have hpi : p i ≠ 0 := by
    intro h; have := hp.2; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hρ : 0 < rho2 p := by
    simp only [rho2]
    fin_cases i
    · exact absurd rfl hi
    all_goals
      simp at hpi
      have := pow_pos (sq_pos_of_ne_zero hpi) 1
      positivity
  exact ⟨hρ, by linarith [kw_nonneg_of_T0 hp.1]⟩

/-- The base point `(0,1,1,1)`. -/
def cpt : V := ![0, 1, 1, 1]

theorem cpt_mem (i : Fin 4) (hi : i ≠ 0) : cpt ∈ P i 1 := by
  refine ⟨by simp [cpt], ?_⟩
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [cpt]

/-- The union of the three positive pieces. -/
def Apos : Set V := P 1 1 ∪ P 2 1 ∪ P 3 1

theorem Apos_preconnected : IsPreconnected Apos :=
  (((P_convex 1 1).isPreconnected.union cpt (cpt_mem 1 (by decide)) (cpt_mem 2 (by decide))
    (P_convex 2 1).isPreconnected).union cpt (Or.inl (cpt_mem 1 (by decide)))
    (cpt_mem 3 (by decide)) (P_convex 3 1).isPreconnected)

theorem Apos_sub : Apos ⊆ dom := by
  rintro p ((h | h) | h)
  · exact P_sub (by decide) 1 h
  · exact P_sub (by decide) 1 h
  · exact P_sub (by decide) 1 h
/-- Shrinking the time coordinate. -/
def shrink (y : V) (s : ℝ) : V := y + ((s - 1) * y 0) • (Pi.single 0 1 : V)

theorem shrink_apply_zero (y : V) (s : ℝ) : shrink y s 0 = s * y 0 := by
  simp [shrink]; ring

theorem shrink_apply_succ (y : V) (s : ℝ) (i : Fin 3) : shrink y s i.succ = y i.succ := by
  simp [shrink]

theorem rho2_shrink (y : V) (s : ℝ) : rho2 (shrink y s) = rho2 y := by
  have h1 := shrink_apply_succ y s 0
  have h2 := shrink_apply_succ y s 1
  have h3 := shrink_apply_succ y s 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2
  have h3' : shrink y s 3 = y 3 := h3
  simp only [rho2, h1, h2, h3']

theorem shrink_mem {y : V} (hy : y ∈ dom) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    shrink y s ∈ dom := by
  refine ⟨by rw [rho2_shrink]; exact hy.1, ?_⟩
  have h := hy.2
  simp only [kw, kX, rho2_shrink, shrink_apply_zero] at h ⊢
  have : (s * y 0) ^ 2 ≤ y 0 ^ 2 := by
    rw [mul_pow]
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg (y 0)]
  linarith

theorem shrink_continuous (y : V) : Continuous (shrink y) := by
  unfold shrink; fun_prop

theorem exists_spatial_ne {y : V} (hy : y ∈ dom) : ∃ i : Fin 4, i ≠ 0 ∧ y i ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have := hy.1
  simp only [rho2, h1, h2, h3] at this
  norm_num at this

theorem dom_preconnected : IsPreconnected dom := by
  apply isPreconnected_of_forall cpt
  intro y hy
  obtain ⟨i, hi0, hyi⟩ := exists_spatial_ne hy
  have hy0 : shrink y 0 ∈ P i (y i) := by
    refine ⟨by rw [shrink_apply_zero]; ring, ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    rw [shrink_apply_succ]
    exact mul_self_pos.mpr hyi
  -- bridge point
  set w : V := fun k => if k = 0 then 0 else if k = i then y i else 1 with hw
  have hwP : w ∈ P i (y i) := by
    refine ⟨by simp [w], ?_⟩
    simpa [w, hi0] using mul_self_pos.mpr hyi
  have hwA : w ∈ Apos := by
    by_cases h1 : i = 1
    · left; right
      refine ⟨by simp [w], ?_⟩
      have : (2 : Fin 4) ≠ i := by rw [h1]; decide
      simp [w, this]
    · left; left
      refine ⟨by simp [w], ?_⟩
      have : (1 : Fin 4) ≠ i := Ne.symm h1
      simp [w, this]
  have hseg : IsPreconnected (shrink y '' Icc 0 1) :=
    isPreconnected_Icc.image _ (shrink_continuous y).continuousOn
  have hB : IsPreconnected (P i (y i) ∪ shrink y '' Icc 0 1) :=
    (P_convex i (y i)).isPreconnected.union (shrink y 0) hy0 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hseg
  refine ⟨Apos ∪ (P i (y i) ∪ shrink y '' Icc 0 1), ?_, Or.inl (Or.inl (Or.inl
    (cpt_mem 1 (by decide)))), Or.inr (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩), ?_⟩
  · rintro _ (h | h | ⟨s, hs, rfl⟩)
    · exact Apos_sub h
    · exact P_sub hi0 _ h
    · exact shrink_mem hy hs
  · simp [shrink]
  · exact Apos_preconnected.union w hwA (Or.inl hwP) hB
instance : PreconnectedSpace KM :=
  Subtype.preconnectedSpace dom_preconnected

theorem mem_dom (p : KM) : p.1 ∈ dom := p.2

theorem kr_pos (p : KM) : 0 < kr p.1 := rK_pos (mem_dom p).2

theorem kF_pos (p : KM) : 0 < kF p.1 := by
  unfold kF
  exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (kr_pos p)

/-! ## The metric -/

/-- Coordinate projection. -/
def proj (i : Fin 4) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The covector `a ↦ y·a` (spatial dot product with the position). -/
def ydot (p : V) : V →L[ℝ] ℝ := p 1 • proj 1 + p 2 • proj 2 + p 3 • proj 3

/-- The Kruskal metric in Cartesian `(T, y)` coordinates. -/
def kG (p : V) : Bilin :=
  (- kF p) • (proj 0).smulRight (proj 0)
  + (kr p ^ 2 / rho2 p) •
      ((proj 1).smulRight (proj 1) + (proj 2).smulRight (proj 2) + (proj 3).smulRight (proj 3))
  + ((kF p - kr p ^ 2) / rho2 p ^ 2) • (ydot p).smulRight (ydot p)

theorem kG_apply (p a b : V) :
    kG p a b = - kF p * (a 0 * b 0)
      + kr p ^ 2 / rho2 p * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3)
      + (kF p - kr p ^ 2) / rho2 p ^ 2 *
          ((p 1 * a 1 + p 2 * a 2 + p 3 * a 3) * (p 1 * b 1 + p 2 * b 2 + p 3 * b 3)) := by
  rfl

theorem kG_symm (p a b : V) : kG p a b = kG p b a := by
  rw [kG_apply, kG_apply]; ring

/-- The metric as a form on tangent spaces of KM. -/
def kform (p : KM) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ := kG p.1

theorem extChartAt_KM (a s : KM) : extChartAt I a s = s.1 := rfl

theorem chartAt_source_KM (a : KM) : (chartAt V a).source = univ := by
  simp [TopologicalSpace.Opens.chartAt_eq]

theorem chart_symm_val (x : KM) {z : V} (hz : z ∈ dom) :
    ((extChartAt I x).symm z).1 = z := by
  have hz' : z ∈ ((chartAt V x.1).subtypeRestr (s := KOpens) ⟨x⟩).target :=
    (chartAt V x.1).map_subtype_source ⟨x⟩ (x := (⟨z, hz⟩ : KM)) (mem_univ _)
  exact (chartAt V x.1).subtypeRestr_symm_apply ⟨x⟩ hz'

theorem fderiv_chart_KM (a b : KM) {z : V} (hz : z ∈ dom) :
    fderivWithin ℝ (extChartAt I a ∘ (extChartAt I b).symm) (range I) z =
      ContinuousLinearMap.id ℝ V := by
  have hev : (extChartAt I a ∘ (extChartAt I b).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_dom.mem_nhds hz] with u hu
    simp only [Function.comp_apply, id]
    rw [extChartAt_KM, chart_symm_val b hu]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [hev.fderiv_eq, fderiv_id]

theorem symm_KM (x y : KM) (v : V) :
    (trivializationAt V (TangentSpace I) x).symm y v = v := by
  have hb : y ∈ (trivializationAt V (TangentSpace I) x).baseSet := by simp [chartAt_source_KM]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hb, TangentBundle.symmL_trivializationAt_eq_core (by simp [chartAt_source_KM]),
    tangentBundleCore_coordChange_achart, extChartAt_KM, fderiv_chart_KM y x y.2]
  rfl

theorem triv_KM (x y : KM) (v : V) :
    (trivializationAt V (TangentSpace I) x ⟨y, v⟩).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  show fderivWithin ℝ (extChartAt I x ∘ (extChartAt I y).symm) (range I) (extChartAt I y y) v = v
  rw [extChartAt_KM, fderiv_chart_KM x y y.2]
  rfl

theorem smooth_of_contDiffAt (x : KM) (h : ContDiffAt ℝ 4 kG x.1) :
    ContMDiffAt I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
      (fun p : KM => TotalSpace.mk' Bilin p (kform p)) x := by
  have h' : ContMDiffAt I 𝓘(ℝ, Bilin) 4 (fun y : KM => kG y.1) x :=
    h.contMDiffAt.comp x (contMDiff_subtype_val x)
  rw [contMDiffAt_section_iff]
  apply h'.congr_of_eventuallyEq
  filter_upwards with y
  ext v w
  rw [hom_trivializationAt_apply]
  have hy : y ∈ (trivializationAt V (TangentSpace I) x).baseSet := by simp [chartAt_source_KM]
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _), symm_KM, symm_KM]
  simp [kform]
  rfl

theorem ydot_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n ydot := by
  unfold ydot
  exact (((coord_contDiff 1).smul contDiff_const).add ((coord_contDiff 2).smul contDiff_const)).add
    ((coord_contDiff 3).smul contDiff_const)

/-- `kG` rewritten with all scalar factors inside the first `smulRight` slot
(avoids `IsBoundedSMul ℝ Bilin`, which instance search does not find). -/
theorem kG_eq (p : V) : kG p =
    ((- kF p) • proj 0).smulRight (proj 0)
    + ((kr p ^ 2 / rho2 p) • proj 1).smulRight (proj 1)
    + ((kr p ^ 2 / rho2 p) • proj 2).smulRight (proj 2)
    + ((kr p ^ 2 / rho2 p) • proj 3).smulRight (proj 3)
    + (((kF p - kr p ^ 2) / rho2 p ^ 2) • ydot p).smulRight (ydot p) := by
  ext a b
  rw [kG_apply]
  simp [ydot, proj, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem kG_contDiffAt {p : V} (hp : p ∈ dom) : ContDiffAt ℝ 4 kG p := by
  have hr := kr_contDiffAt hp
  have hF := kF_contDiffAt hp
  have hρ : ContDiffAt ℝ 4 rho2 p := rho2_contDiff.contDiffAt
  have hρ0 : rho2 p ≠ 0 := hp.1.ne'
  have hc : ContDiffAt ℝ 4 (fun q => kr q ^ 2 / rho2 q) p := (hr.pow 2).div hρ hρ0
  have hc2 : ContDiffAt ℝ 4 (fun q => (kF q - kr q ^ 2) / rho2 q ^ 2) p :=
    (hF.sub (hr.pow 2)).div (hρ.pow 2) (pow_ne_zero 2 hρ0)
  have hy : ContDiffAt ℝ 4 ydot p := ydot_contDiff.contDiffAt
  rw [show kG = _ from funext kG_eq]
  exact ((((hF.neg.smul contDiffAt_const).smulRight contDiffAt_const).add
    ((hc.smul contDiffAt_const).smulRight contDiffAt_const)).add
    ((hc.smul contDiffAt_const).smulRight contDiffAt_const)).add
    ((hc.smul contDiffAt_const).smulRight contDiffAt_const) |>.add
    ((hc2.smul hy).smulRight hy)

/-! ## Lorentz signature and nondegeneracy -/

/-- The pointwise frame map `v ↦ (s v⁰, a v' + b (y·v') y)`. -/
def frameFun (s a b : ℝ) (y v : V) : V :=
  ![s * v 0,
    a * v 1 + b * (y 1 * v 1 + y 2 * v 2 + y 3 * v 3) * y 1,
    a * v 2 + b * (y 1 * v 1 + y 2 * v 2 + y 3 * v 3) * y 2,
    a * v 3 + b * (y 1 * v 1 + y 2 * v 2 + y 3 * v 3) * y 3]

def frameLin (s a b : ℝ) (y : V) : V →ₗ[ℝ] V where
  toFun := frameFun s a b y
  map_add' v w := by
    funext i; fin_cases i <;> simp [frameFun] <;> ring
  map_smul' c v := by
    funext i; fin_cases i <;> simp [frameFun] <;> ring

theorem frameFun_left_inv {s a b s' a' b' : ℝ} (y : V) (hs : s' * s = 1) (ha : a' * a = 1)
    (hb : a' * b + b' * a + b' * b * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = 0) (v : V) :
    frameFun s' a' b' y (frameFun s a b y v) = v := by
  funext i
  fin_cases i
  · simp [frameFun]; rw [← mul_assoc, hs, one_mul]
  · simp [frameFun]
    linear_combination (y 1 * v 1 + y 2 * v 2 + y 3 * v 3) * y 1 * hb + v 1 * ha
  · simp [frameFun]
    linear_combination (y 1 * v 1 + y 2 * v 2 + y 3 * v 3) * y 2 * hb + v 2 * ha
  · simp [frameFun]
    linear_combination (y 1 * v 1 + y 2 * v 2 + y 3 * v 3) * y 3 * hb + v 3 * ha

theorem frameLin_injective {s a b : ℝ} (y : V) (hs : s ≠ 0) (ha : a ≠ 0)
    (hab : a + b * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≠ 0) :
    Function.Injective (frameLin s a b y) := by
  intro v w h
  have key : ∀ u, frameFun s⁻¹ a⁻¹ (- b / (a * (a + b * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)))) y
      (frameFun s a b y u) = u := fun u =>
    frameFun_left_inv y (inv_mul_cancel₀ hs) (inv_mul_cancel₀ ha) (by field_simp; ring) u
  rw [← key v, ← key w]
  exact congrArg _ h

theorem lorentz_alg {F r R sF ρ : ℝ} (hs : sF ^ 2 = F) (hρ : ρ ^ 2 = R) (hρ0 : 0 < ρ)
    (v0 w0 sv sw vw : ℝ) :
    - F * (v0 * w0) + r ^ 2 / R * vw + (F - r ^ 2) / R ^ 2 * (sv * sw)
      = -((sF * v0) * (sF * w0)) + ((r / ρ) ^ 2 * vw
        + (2 * (r / ρ) * ((sF - r) / ρ ^ 3) + ((sF - r) / ρ ^ 3) ^ 2 * R) * (sv * sw)) := by
  subst hs hρ
  field_simp
  ring

theorem kG_lorentz_at (p : V) (hp : p ∈ dom) (hF : 0 < kF p) :
    ∃ L : V ≃L[ℝ] V, ∀ v w, kG p v w = ∑ a, sigDiag 3 (-1) a * L v a * L w a := by
  set R := rho2 p with hR
  set ρ := Real.sqrt R
  set sF := Real.sqrt (kF p)
  set r := kr p
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hp.1
  have hρ2 : ρ ^ 2 = R := Real.sq_sqrt hp.1.le
  have hs0 : 0 < sF := Real.sqrt_pos.mpr hF
  have hs2 : sF ^ 2 = kF p := Real.sq_sqrt hF.le
  have hr0 : 0 < r := kr_pos' hp
  set a := r / ρ
  set b := (sF - r) / ρ ^ 3
  have ha : a ≠ 0 := (div_pos hr0 hρ0).ne'
  have hab : a + b * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) ≠ 0 := by
    have : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = ρ ^ 2 := by rw [hρ2]; rfl
    rw [this]
    have : a + b * ρ ^ 2 = sF / ρ := by
      simp only [a, b]; field_simp; ring
    rw [this]; exact (div_pos hs0 hρ0).ne'
  let L := (LinearEquiv.ofInjectiveEndo (frameLin sF a b p)
    (frameLin_injective p hs0.ne' ha hab)).toContinuousLinearEquiv
  refine ⟨L, fun v w => ?_⟩
  have hL : ∀ u, L u = frameFun sF a b p u := fun u => rfl
  rw [hL, hL, kG_apply, Fin.sum_univ_four]
  have h1 : sigDiag 3 (-1) 1 = 1 := sigDiag_succ 3 (-1) 0
  have h2 : sigDiag 3 (-1) 2 = 1 := sigDiag_succ 3 (-1) 1
  have h3 : sigDiag 3 (-1) 3 = 1 := sigDiag_succ 3 (-1) 2
  rw [sigDiag_zero, h1, h2, h3]
  simp only [frameFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [lorentz_alg hs2 hρ2 hρ0 (v 0) (w 0) (p 1 * v 1 + p 2 * v 2 + p 3 * v 3)
    (p 1 * w 1 + p 2 * w 2 + p 3 * w 3) (v 1 * w 1 + v 2 * w 2 + v 3 * w 3)]
  have hR' : R = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := rfl
  rw [hR']
  ring

/-- A form with a Lorentz frame is nondegenerate. -/
theorem injective_of_frame (q : V →L[ℝ] V →L[ℝ] ℝ) (L : V ≃L[ℝ] V)
    (hq : ∀ v w, q v w = ∑ a, sigDiag 3 (-1) a * L v a * L w a) : Function.Injective q := by
  intro u₁ u₂ h
  have hz : ∀ w, q (u₁ - u₂) w = 0 := fun w => by simp [h]
  set z := L (u₁ - u₂)
  have key := hz (L.symm (fun a => sigDiag 3 (-1) a * z a))
  rw [hq, ContinuousLinearEquiv.apply_symm_apply] at key
  have hsq : ∑ a, z a ^ 2 = 0 := by
    rw [← key]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := sigDiag_mul_self (n := 3) (s := -1) (by norm_num) a
    simp only [z]
    linear_combination (-(L (u₁ - u₂) a) ^ 2) * this
  have hz0 : z = 0 := by
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp hsq a
      (Finset.mem_univ _)
    simpa using this
  have : u₁ - u₂ = 0 := L.injective (by rw [map_zero]; exact hz0)
  exact sub_eq_zero.mp this

theorem kG_nondegenerate (p : KM) : Function.Injective (kform p) := by
  obtain ⟨L, hL⟩ := kG_lorentz_at p.1 p.2 (kF_pos p)
  exact injective_of_frame (kG p.1) L hL

theorem kG_smooth :
    ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
      (fun p : KM => TotalSpace.mk' Bilin p (kform p)) :=
  fun x => smooth_of_contDiffAt x (kG_contDiffAt x.2)

/-- The Kruskal metric. -/
def kruskal : C4Metric KM where
  form := kform
  symm p v w := kG_symm p.1 v w
  nondegenerate p := kG_nondegenerate p
  smooth := kG_smooth

theorem kruskal_form (p : KM) (v w : TangentSpace I p) :
    kruskal.form p v w = kG p.1 v w := rfl

theorem kruskal_lorentz : LorentzSignature kruskal.form := by
  intro p
  exact kG_lorentz_at p.1 p.2 (kF_pos p)

/-! ## Time orientation `∂_T` -/

/-- The coordinate vector `∂_T`. -/
def e0 : V := Pi.single 0 1

theorem W0_continuous :
    Continuous (fun p : KM => (⟨p, e0⟩ : TangentBundle I KM)) := by
  have h : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, V)) 1
      (fun p : KM => TotalSpace.mk' V (E := TangentSpace I) p (show TangentSpace I p from e0)) := by
    intro x
    rw [contMDiffAt_section_iff]
    apply (contMDiffAt_const (c := e0)).congr_of_eventuallyEq
    filter_upwards with y
    exact triv_KM x y e0
  exact h.continuous

/-- Time orientation by `∂_T`; future means `T` increasing. -/
def W0 : kruskal.TimeOrientation where
  field _ := e0
  continuous := W0_continuous
  timelike p := by
    show kG p.1 e0 e0 < 0
    rw [kG_apply]
    simp [e0]
    exact kF_pos p

/-! ## The Cauchy set `T = 0` -/

/-- The candidate Cauchy set `{T = 0}`. -/
def C0 : Set KM := {p | p.1 0 = 0}

/-! ## The trapped sphere -/

/-- The unit round two-sphere. -/
def S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : TopologicalSpace S2 := inferInstanceAs (TopologicalSpace (Metric.sphere _ _))
instance : CompactSpace S2 := inferInstanceAs (CompactSpace (Metric.sphere _ _))
instance : T2Space S2 := inferInstanceAs (T2Space (Metric.sphere _ _))
instance : Nonempty S2 :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- `EuclideanSpace ℝ (Fin 2)` charted over `Fin 2 → ℝ` by the standard linear equivalence. -/
scoped instance chartedE2 : ChartedSpace B (EuclideanSpace ℝ (Fin 2)) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toOpenPartialHomeomorph).singletonChartedSpace
    (by simp)

/-- The sphere's charts: Mathlib's stereographic charts followed by the linear
equivalence `EuclideanSpace ℝ (Fin 2) ≃ (Fin 2 → ℝ)`. -/
instance chartedS2 : ChartedSpace B S2 :=
  ChartedSpace.comp B (EuclideanSpace ℝ (Fin 2)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The linear equivalence used for the chart on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Eq2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] B := EuclideanSpace.equiv (Fin 2) ℝ

instance isManifoldS2 : IsManifold Iₛ 3 S2 := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨f, hf, e1, he1, rfl⟩ ⟨f', hf', e2, he2, rfl⟩
  have h1 : e1 = (Eq2.toHomeomorph.toOpenPartialHomeomorph) := he1
  have h2 : e2 = (Eq2.toHomeomorph.toOpenPartialHomeomorph) := he2
  subst h1 h2
  have hc := HasGroupoid.compatible (G := contDiffGroupoid ω (𝓡 2)) hf hf'
  have hX : ContDiffOn ℝ ω (f.symm ≫ₕ f') (f.symm ≫ₕ f').source := by
    have := hc.1
    simpa [contDiffPregroupoid] using this
  have key : ContDiffOn ℝ 3 (Eq2 ∘ (f.symm ≫ₕ f') ∘ Eq2.symm)
      (Eq2.symm ⁻¹' (f.symm ≫ₕ f').source) :=
    Eq2.contDiff.comp_contDiffOn
      ((hX.of_le le_top).comp Eq2.symm.contDiff.contDiffOn (fun _ h => h))
  refine (key.mono ?_).congr ?_
  · intro z hz
    exact ⟨hz.1.1.2, hz.1.2.1⟩
  · intro z _
    rfl

/-- The Kruskal time of the trapped sphere (inside the future horizon `T > |X|`). -/
def T₀ : ℝ := 1 / 2

/-- Ambient coordinates of the sphere point `s` at time `T₀`, radius `|y| = 1`. -/
def sphereCoord (s : S2) : V :=
  ![T₀, (s.1 : EuclideanSpace ℝ (Fin 3)) 0, (s.1 : EuclideanSpace ℝ (Fin 3)) 1,
    (s.1 : EuclideanSpace ℝ (Fin 3)) 2]

theorem rho2_sphereCoord (s : S2) : rho2 (sphereCoord s) = 1 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
  simpa [rho2, sphereCoord] using h

theorem sphereCoord_mem (s : S2) : sphereCoord s ∈ dom := by
  refine ⟨by rw [rho2_sphereCoord]; norm_num, ?_⟩
  simp only [kw, kX, rho2_sphereCoord, Real.log_one]
  simp [sphereCoord, T₀]
  norm_num

/-- The embedding of the round sphere at `T = T₀`, `|y| = 1` (so `X = 0`, `r < 1`). -/
def embed (s : S2) : KM := ⟨sphereCoord s, sphereCoord_mem s⟩

theorem continuous_S2_val :
    Continuous (fun s : S2 => (s.1 : EuclideanSpace ℝ (Fin 3))) := continuous_subtype_val

theorem continuous_sphereCoord : Continuous sphereCoord := by
  have hv := continuous_S2_val
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact (continuous_apply (0 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hv)
  · exact (continuous_apply (1 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hv)
  · exact (continuous_apply (2 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hv)

theorem sphereCoord_injective : Function.Injective sphereCoord := by
  intro s t h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [sphereCoord] at h1 h2 h3
  have : (s.1 : EuclideanSpace ℝ (Fin 3)) = t.1 := by
    ext i; fin_cases i
    · exact h1
    · exact h2
    · exact h3
  exact Subtype.ext this

theorem embed_isEmbedding : Topology.IsEmbedding embed := by
  have hc : Continuous embed := continuous_sphereCoord.subtype_mk _
  have hi : Function.Injective embed := fun s t h =>
    sphereCoord_injective (congrArg Subtype.val h)
  exact (hc.isClosedEmbedding hi).isEmbedding

/-! ## Smoothness -/

/-- The standard sphere with Mathlib's manifold structure. -/
abbrev Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The identity `S2 → Sph`, changing the charted-space structure. -/
def toSph (s : S2) : Sph := s

theorem toSph_contMDiff : ContMDiff Iₛ (𝓡 2) 3 toSph := by
  rw [contMDiff_iff]
  refine ⟨continuous_id, fun x y => ?_⟩
  have hcc : ContDiffOn ℝ ω (extChartAt (𝓡 2) y ∘ (extChartAt (𝓡 2) (toSph x)).symm)
      ((extChartAt (𝓡 2) (toSph x)).symm ≫ extChartAt (𝓡 2) y).source :=
    contDiffOn_ext_coord_change y (toSph x)
  have key := (hcc.of_le (m := 3) le_top).comp Eq2.symm.contDiff.contDiffOn (s := Eq2.symm ⁻¹'
    ((extChartAt (𝓡 2) (toSph x)).symm ≫ extChartAt (𝓡 2) y).source) (fun _ h => h)
  refine (key.mono ?_).congr ?_
  · intro z hz
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    refine ⟨⟨by simp, hz2.2⟩, hz3⟩
  · intro z _
    rfl

/-- The linear part of the ambient embedding `x ↦ (T₀, x₀, x₁, x₂)`. -/
def affL : EuclideanSpace ℝ (Fin 3) →L[ℝ] V :=
  ContinuousLinearMap.pi
    ![0, EuclideanSpace.proj (0 : Fin 3), EuclideanSpace.proj (1 : Fin 3),
      EuclideanSpace.proj (2 : Fin 3)]

theorem affL_apply (x : EuclideanSpace ℝ (Fin 3)) :
    affL x = ![0, x 0, x 1, x 2] := by
  funext i
  fin_cases i <;> simp [affL]

/-- The affine ambient embedding `x ↦ (T₀, x₀, x₁, x₂)`. -/
def affA (x : EuclideanSpace ℝ (Fin 3)) : V := ![T₀, 0, 0, 0] + affL x

theorem affA_contDiff : ContDiff ℝ ω affA :=
  contDiff_const.add affL.contDiff

theorem affA_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt affA affL x :=
  affL.hasFDerivAt.const_add _

theorem sphereCoord_eq (s : S2) : sphereCoord s = affA s.1 := by
  funext i
  fin_cases i <;> simp [sphereCoord, affA, affL_apply]

/-- `embed` on the standard sphere. -/
def embedS (x : Sph) : KM := embed x

theorem embed_eq_comp : embed = embedS ∘ toSph := rfl

theorem continuous_embed : Continuous embed := continuous_sphereCoord.subtype_mk _

theorem embedS_contMDiff : ContMDiff (𝓡 2) I 3 embedS := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨continuous_embed.continuousAt, ?_⟩
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, V) 3 (affA ∘ (Subtype.val : Sph → EuclideanSpace ℝ (Fin 3))) :=
    (affA_contDiff.of_le le_top).contMDiff.comp contMDiff_coe_sphere
  have heq : (extChartAt I (embedS x) ∘ embedS) =
      (affA ∘ (Subtype.val : Sph → EuclideanSpace ℝ (Fin 3))) := by
    funext y
    exact sphereCoord_eq y
  rw [heq]
  exact h x

theorem embed_contMDiff : ContMDiff Iₛ I 3 embed := by
  rw [embed_eq_comp]
  exact embedS_contMDiff.comp toSph_contMDiff

/-! ## The differential of the embedding -/

theorem mfderiv_toSph (s : S2) :
    mfderiv Iₛ (𝓡 2) toSph s = (Eq2.symm : B →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd : MDifferentiableAt Iₛ (𝓡 2) toSph s :=
    (toSph_contMDiff s).mdifferentiableAt (by norm_num)
  rw [hd.mfderiv_abuse]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hev : writtenInExtChartAt Iₛ (𝓡 2) s toSph =ᶠ[𝓝 (extChartAt Iₛ s s)] Eq2.symm := by
    filter_upwards [(extChartAt_target_mem_nhds s :
      (extChartAt Iₛ s).target ∈ 𝓝 (extChartAt Iₛ s s))] with z hz
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) (toSph s)).right_inv hz.2.2
  rw [hev.fderiv_eq]
  exact Eq2.symm.fderiv

theorem contMDiff_sphereCoord : ContMDiff Iₛ 𝓘(ℝ, V) 3 sphereCoord :=
  contMDiff_subtype_val.comp embed_contMDiff

theorem mfderiv_embed_eq_sphereCoord (s : S2) :
    mfderiv Iₛ I embed s = mfderiv Iₛ 𝓘(ℝ, V) sphereCoord s := by
  rw [(embed_contMDiff s).mdifferentiableAt (by norm_num) |>.mfderiv_abuse,
    (contMDiff_sphereCoord s).mdifferentiableAt (by norm_num) |>.mfderiv_abuse]
  rfl

theorem sphereCoord_eq_comp :
    sphereCoord = affA ∘ (Subtype.val : Sph → EuclideanSpace ℝ (Fin 3)) ∘ toSph := by
  funext s
  exact sphereCoord_eq s

/-- The differential of the sphere inclusion (Mathlib charts). -/
abbrev ιd (s : S2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (Subtype.val : Sph → EuclideanSpace ℝ (Fin 3)) (toSph s)

theorem mfderiv_embed_apply (s : S2) (w : B) :
    mfderiv Iₛ I embed s w = affL (ιd s (Eq2.symm w)) := by
  have h1 : MDifferentiableAt Iₛ (𝓡 2) toSph s :=
    (toSph_contMDiff s).mdifferentiableAt (by norm_num)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Sph → EuclideanSpace ℝ (Fin 3)) (toSph s) :=
    (contMDiff_coe_sphere (m := 3) (toSph s)).mdifferentiableAt (by norm_num)
  have hc : (mfderiv Iₛ 𝓘(ℝ, V) sphereCoord s : B →L[ℝ] V) =
      mfderiv Iₛ 𝓘(ℝ, V) (affA ∘ Subtype.val ∘ toSph) s :=
    mfderiv_congr sphereCoord_eq_comp
  have h4 : HasMFDerivAt Iₛ 𝓘(ℝ, V) (affA ∘ Subtype.val ∘ toSph) s
      (affL ∘L ιd s ∘L (Eq2.symm : B →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    have hA : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, V) affA
        ((toSph s : Sph) : EuclideanSpace ℝ (Fin 3)) affL :=
      (affA_hasFDerivAt _).hasMFDerivAt
    have hv := h2.hasMFDerivAt
    have ht : HasMFDerivAt Iₛ (𝓡 2) toSph s (Eq2.symm : B →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [← mfderiv_toSph]; exact h1.hasMFDerivAt
    exact hA.comp s (hv.comp s ht)
  have := congrArg (fun L : B →L[ℝ] V => L w) (hc.trans h4.mfderiv)
  rw [mfderiv_embed_eq_sphereCoord]
  exact this

theorem ιd_injective (s : S2) : Function.Injective (ιd s) :=
  injective_mvfderiv_subtypeVal_sphere (n := 2) (toSph s)

theorem ιd_range (s : S2) : (ιd s).range = (ℝ ∙ (s.1 : EuclideanSpace ℝ (Fin 3)))ᗮ :=
  range_mvfderiv_subtypeVal (n := 2) (toSph s)

theorem ιd_perp (s : S2) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ (ιd s).range) :
    (s.1 : EuclideanSpace ℝ (Fin 3)) 0 * x 0 + (s.1 : EuclideanSpace ℝ (Fin 3)) 1 * x 1
      + (s.1 : EuclideanSpace ℝ (Fin 3)) 2 * x 2 = 0 := by
  rw [ιd_range, Submodule.mem_orthogonal_singleton_iff_inner_right] at hx
  simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using hx

theorem sumsq_pos_of_ne_zero (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  by_contra hneg
  apply hx
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem embed_spacelike : kruskal.Spacelike embed := by
  intro s w hw
  set u := ιd s (Eq2.symm w) with hu
  have hu0 : u ≠ 0 := by
    intro h
    apply hw
    have : Eq2.symm w = 0 := (ιd_injective s) (by rw [← hu, h, map_zero])
    exact Eq2.symm.injective (this.trans (map_zero _).symm)
  have hperp := ιd_perp s u (LinearMap.mem_range_self _ _)
  suffices key : ∀ X : V, X = affL u → 0 < kG (embed s).1 X X from
    key _ (mfderiv_embed_apply s w)
  rintro X rfl
  have hpos := sumsq_pos_of_ne_zero u hu0
  have hr := rho2_sphereCoord s
  have hkr := kr_pos (embed s)
  have e1 : (embed s).1 = sphereCoord s := rfl
  rw [e1] at hkr ⊢
  set p := sphereCoord s with hp
  have hp1 : p 1 = (s.1 : EuclideanSpace ℝ (Fin 3)) 0 := rfl
  have hp2 : p 2 = (s.1 : EuclideanSpace ℝ (Fin 3)) 1 := rfl
  have hp3 : p 3 = (s.1 : EuclideanSpace ℝ (Fin 3)) 2 := rfl
  rw [kG_apply, affL_apply, hp1, hp2, hp3, hr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hperp]
  have : 0 < kr p ^ 2 := by positivity
  nlinarith

/-! ## The tangent space of the embedded sphere -/

theorem embed_tangent_iff (s : S2) (v : V) :
    v ∈ Set.range (mfderiv Iₛ I embed s) ↔
      v 0 = 0 ∧ (s.1 : EuclideanSpace ℝ (Fin 3)) 0 * v 1
        + (s.1 : EuclideanSpace ℝ (Fin 3)) 1 * v 2 + (s.1 : EuclideanSpace ℝ (Fin 3)) 2 * v 3 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := (mfderiv_embed_apply s w).symm.trans hw
    have hperp := ιd_perp s (ιd s (Eq2.symm w)) (LinearMap.mem_range_self _ _)
    subst h
    simp only [affL_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact ⟨trivial, hperp⟩
  · rintro ⟨h0, hperp⟩
    set x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![v 1, v 2, v 3] with hx
    have hxmem : x ∈ (ιd s).range := by
      rw [ιd_range, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [hx, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith
    obtain ⟨y, hy⟩ := hxmem
    refine ⟨Eq2 y, ?_⟩
    rw [mfderiv_embed_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    change affL (ιd s y) = v
    have hy' : ιd s y = x := hy
    rw [hy', affL_apply]
    funext i
    fin_cases i
    · simpa using h0.symm
    · simp [hx]
    · simp [hx]
    · simp [hx]

end PseudoRiemannian.Penrose.KruskalWitness
