import PseudoRiemannian.Penrose
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Contracting dust FLRW spacetime

Spatially flat dust FLRW, time-reversed (contracting towards the big crunch at `t = 0`):
`M = {(t, x) ∈ ℝ × ℝ³ : t < 0}`, `g = −dt² + a(t)² |dx|²`, `a(t) = (−t)^{2/3}`.
`a > 0`, `ȧ = −(2/3)(−t)^{−1/3} < 0`, and `ȧ² − a ä = (2/3)(−t)^{−2/3} > 0`, so for every
null `k`, `Ric(k,k) = 2 (ȧ² − a ä)/a² (k⁰)² ≥ 0` (dust with positive density).

Time orientation `∂_t`; Cauchy set `{t = −1}`; trapped surface: the coordinate sphere
`|x| = 2` at `t = −1` (where `a = 1`, `ȧ = −2/3`), with null expansions
`θ± = 2(ȧ/a ± 1/(a R)) = −1/3, −7/3 < 0`.

Adapted from the contracting model supplied by the AI-assisted referee.
The open domain keeps the scale factor smooth wherever the metric is used.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.FLRWWitness

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] ℝ)

/-! ## Scale factor -/

/-- Dust scale factor `a(t) = (−t)^{2/3}` (meaningful for `t < 0`). -/
def sa (t : ℝ) : ℝ := (-t) ^ ((2 : ℝ) / 3)

theorem sa_pos {t : ℝ} (ht : t < 0) : 0 < sa t := Real.rpow_pos_of_pos (by linarith) _

theorem sa_neg_one : sa (-1) = 1 := by simp [sa]

theorem sa_contDiffAt {n : WithTop ℕ∞} {t : ℝ} (ht : t < 0) : ContDiffAt ℝ n sa t := by
  have h : ContDiffAt ℝ n (fun x : ℝ => -x) t := contDiffAt_id.neg
  exact h.rpow_const_of_ne (by simp; exact ht.ne)

theorem sa_contDiffOn : ContDiffOn ℝ ⊤ sa (Iio 0) :=
  fun _ ht => (sa_contDiffAt ht).contDiffWithinAt

/-- `ȧ = −(2/3)(−t)^{−1/3}`. -/
theorem sa_hasDerivAt {t : ℝ} (ht : t < 0) :
    HasDerivAt sa (-(2 / 3) * (-t) ^ (-(1 : ℝ) / 3)) t := by
  have h := (hasDerivAt_neg t).rpow_const (p := (2 : ℝ) / 3) (Or.inl (by linarith))
  have e : sa = fun x => (-x) ^ ((2 : ℝ) / 3) := rfl
  rw [e]
  convert h using 1
  have : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by norm_num
  rw [this]; ring

/-! ## The manifold -/

/-- The contracting half `t < 0`. -/
def dom : Set V := {p | p 0 < 0}

theorem isOpen_dom : IsOpen dom := isOpen_lt (continuous_apply 0) continuous_const

def FOpens : TopologicalSpace.Opens V := ⟨dom, isOpen_dom⟩

/-- The FLRW spacetime manifold (Mathlib's open-subset manifold structure). -/
abbrev FM : Type := FOpens

theorem convex_dom : Convex ℝ dom := convex_halfSpace_lt (f := fun p : V => p 0)
  (IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)) 0

instance : PreconnectedSpace FM :=
  Subtype.preconnectedSpace convex_dom.isPreconnected

theorem mem_dom (p : FM) : p.1 ∈ dom := p.2

theorem sa_pos' (p : FM) : 0 < sa (p.1 0) := sa_pos (mem_dom p)

/-! ## The metric -/

def proj (i : Fin 4) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- `g = −dt² + a(t)² (dx² + dy² + dz²)` in Cartesian coordinates. -/
def fG (p : V) : Bilin :=
  (-1 : ℝ) • (proj 0).smulRight (proj 0)
  + (sa (p 0) ^ 2) •
      ((proj 1).smulRight (proj 1) + (proj 2).smulRight (proj 2) + (proj 3).smulRight (proj 3))

theorem fG_apply (p a b : V) :
    fG p a b = - (a 0 * b 0) + sa (p 0) ^ 2 * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
  change -1 * (a 0 * b 0) + sa (p 0) ^ 2 * (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) = _
  rw [neg_one_mul]

theorem fG_symm (p a b : V) : fG p a b = fG p b a := by
  rw [fG_apply, fG_apply]; ring

def fform (p : FM) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ := fG p.1

/-! ## Charts on the open subset -/

theorem extChartAt_FM (a s : FM) : extChartAt I a s = s.1 := rfl

theorem chartAt_source_FM (a : FM) : (chartAt V a).source = univ := by
  simp [TopologicalSpace.Opens.chartAt_eq]

theorem chart_symm_val (x : FM) {z : V} (hz : z ∈ dom) :
    ((extChartAt I x).symm z).1 = z := by
  have hz' : z ∈ ((chartAt V x.1).subtypeRestr (s := FOpens) ⟨x⟩).target :=
    (chartAt V x.1).map_subtype_source ⟨x⟩ (x := (⟨z, hz⟩ : FM)) (mem_univ _)
  exact (chartAt V x.1).subtypeRestr_symm_apply ⟨x⟩ hz'

theorem fderiv_chart_FM (a b : FM) {z : V} (hz : z ∈ dom) :
    fderivWithin ℝ (extChartAt I a ∘ (extChartAt I b).symm) (range I) z =
      ContinuousLinearMap.id ℝ V := by
  have hev : (extChartAt I a ∘ (extChartAt I b).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_dom.mem_nhds hz] with u hu
    simp only [Function.comp_apply, id]
    rw [extChartAt_FM, chart_symm_val b hu]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [hev.fderiv_eq, fderiv_id]

theorem symm_FM (x y : FM) (v : V) :
    (trivializationAt V (TangentSpace I) x).symm y v = v := by
  have hb : y ∈ (trivializationAt V (TangentSpace I) x).baseSet := by simp [chartAt_source_FM]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hb, TangentBundle.symmL_trivializationAt_eq_core (by simp [chartAt_source_FM]),
    tangentBundleCore_coordChange_achart, extChartAt_FM, fderiv_chart_FM y x y.2]
  rfl

theorem triv_FM (x y : FM) (v : V) :
    (trivializationAt V (TangentSpace I) x ⟨y, v⟩).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  show fderivWithin ℝ (extChartAt I x ∘ (extChartAt I y).symm) (range I) (extChartAt I y y) v = v
  rw [extChartAt_FM, fderiv_chart_FM x y y.2]
  rfl

theorem smooth_of_contDiffAt (x : FM) (h : ContDiffAt ℝ 4 fG x.1) :
    ContMDiffAt I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
      (fun p : FM => TotalSpace.mk' Bilin p (fform p)) x := by
  have h' : ContMDiffAt I 𝓘(ℝ, Bilin) 4 (fun y : FM => fG y.1) x :=
    h.contMDiffAt.comp x (contMDiff_subtype_val x)
  rw [contMDiffAt_section_iff]
  apply h'.congr_of_eventuallyEq
  filter_upwards with y
  ext v w
  rw [hom_trivializationAt_apply]
  have hy : y ∈ (trivializationAt V (TangentSpace I) x).baseSet := by simp [chartAt_source_FM]
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _), symm_FM, symm_FM]
  simp [fform]
  rfl

/-! ## Smoothness of the metric -/

theorem coord_contDiff {n : WithTop ℕ∞} (i : Fin 4) : ContDiff ℝ n (fun p : V => p i) :=
  contDiff_apply ℝ (fun _ => ℝ) i

/-- `fG` with all scalar factors inside the first `smulRight` slot. -/
theorem fG_eq (p : V) : fG p =
    ((-1 : ℝ) • proj 0).smulRight (proj 0)
    + ((sa (p 0) ^ 2) • proj 1).smulRight (proj 1)
    + ((sa (p 0) ^ 2) • proj 2).smulRight (proj 2)
    + ((sa (p 0) ^ 2) • proj 3).smulRight (proj 3) := by
  ext a b
  rw [fG_apply]
  simp [proj, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem fG_contDiffAt {p : V} (hp : p ∈ dom) : ContDiffAt ℝ 4 fG p := by
  have hs : ContDiffAt ℝ 4 (fun q : V => sa (q 0)) p :=
    (sa_contDiffAt hp).comp p (coord_contDiff 0).contDiffAt
  have hc : ContDiffAt ℝ 4 (fun q : V => sa (q 0) ^ 2) p := hs.pow 2
  have hk : ∀ i : Fin 4, ContDiffAt ℝ 4
      (fun q : V => (((sa (q 0) ^ 2) • proj i).smulRight (proj i) : Bilin)) p := fun i =>
    (hc.smul (contDiffAt_const (c := proj i))).smulRight (contDiffAt_const (c := proj i))
  have h0 : ContDiffAt ℝ 4 (fun _ : V => (((-1 : ℝ) • proj 0).smulRight (proj 0) : Bilin)) p :=
    contDiffAt_const
  have hsum := ((h0.add (hk 1)).add (hk 2)).add (hk 3)
  rw [show fG = _ from funext fG_eq]
  exact hsum

/-! ## Lorentz frame and nondegeneracy -/

/-- The pointwise frame `v ↦ (v⁰, a v¹, a v², a v³)`. -/
def frameFun (a : ℝ) (v : V) : V := ![v 0, a * v 1, a * v 2, a * v 3]

def frameLin (a : ℝ) : V →ₗ[ℝ] V where
  toFun := frameFun a
  map_add' v w := by
    funext i; fin_cases i <;> simp [frameFun] <;> ring
  map_smul' c v := by
    funext i; fin_cases i <;> simp [frameFun] <;> ring

theorem frameLin_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective (frameLin a) := by
  intro v w h
  have key : ∀ u, frameFun a⁻¹ (frameFun a u) = u := fun u => by
    funext i
    fin_cases i <;> simp [frameFun] <;> field_simp
  rw [← key v, ← key w]
  exact congrArg _ h

theorem fG_lorentz_at (p : V) (hp : p ∈ dom) :
    ∃ L : V ≃L[ℝ] V, ∀ v w, fG p v w = ∑ a, sigDiag 3 (-1) a * L v a * L w a := by
  have ha : sa (p 0) ≠ 0 := (sa_pos hp).ne'
  let L := (LinearEquiv.ofInjectiveEndo (frameLin (sa (p 0)))
    (frameLin_injective ha)).toContinuousLinearEquiv
  refine ⟨L, fun v w => ?_⟩
  have hL : ∀ u, L u = frameFun (sa (p 0)) u := fun u => rfl
  rw [hL, hL, fG_apply, Fin.sum_univ_four]
  have h1 : sigDiag 3 (-1) 1 = 1 := sigDiag_succ 3 (-1) 0
  have h2 : sigDiag 3 (-1) 2 = 1 := sigDiag_succ 3 (-1) 1
  have h3 : sigDiag 3 (-1) 3 = 1 := sigDiag_succ 3 (-1) 2
  rw [sigDiag_zero, h1, h2, h3]
  simp only [frameFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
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

theorem fG_nondegenerate (p : FM) : Function.Injective (fform p) := by
  obtain ⟨L, hL⟩ := fG_lorentz_at p.1 p.2
  exact injective_of_frame (fG p.1) L hL

theorem fG_smooth :
    ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
      (fun p : FM => TotalSpace.mk' Bilin p (fform p)) :=
  fun x => smooth_of_contDiffAt x (fG_contDiffAt x.2)

/-- The contracting dust FLRW metric. -/
def flrw : C4Metric FM where
  form := fform
  symm p v w := fG_symm p.1 v w
  nondegenerate p := fG_nondegenerate p
  smooth := fG_smooth

theorem flrw_form (p : FM) (v w : TangentSpace I p) : flrw.form p v w = fG p.1 v w := rfl

theorem flrw_lorentz : LorentzSignature flrw.form := by
  intro p
  exact fG_lorentz_at p.1 p.2

/-! ## Time orientation `∂_t` -/

def e0 : V := Pi.single 0 1

theorem W0_continuous :
    Continuous (fun p : FM => (⟨p, e0⟩ : TangentBundle I FM)) := by
  have h : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, V)) 1
      (fun p : FM => TotalSpace.mk' V (E := TangentSpace I) p (show TangentSpace I p from e0)) := by
    intro x
    rw [contMDiffAt_section_iff]
    apply (contMDiffAt_const (c := e0)).congr_of_eventuallyEq
    filter_upwards with y
    exact triv_FM x y e0
  exact h.continuous

def W0 : flrw.TimeOrientation where
  field _ := e0
  continuous := W0_continuous
  timelike p := by
    show fG p.1 e0 e0 < 0
    rw [fG_apply]
    simp [e0]

/-! ## Cauchy set `t = −1` -/

def C0 : Set FM := {p | p.1 0 = -1}

/-! ## The trapped sphere -/

def S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : TopologicalSpace S2 := inferInstanceAs (TopologicalSpace (Metric.sphere _ _))
instance : CompactSpace S2 := inferInstanceAs (CompactSpace (Metric.sphere _ _))
instance : T2Space S2 := inferInstanceAs (T2Space (Metric.sphere _ _))
instance : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

scoped instance chartedE2 : ChartedSpace B (EuclideanSpace ℝ (Fin 2)) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toOpenPartialHomeomorph).singletonChartedSpace
    (by simp)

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

/-- Time of the trapped sphere. -/
def t₀ : ℝ := -1

/-- Coordinate radius of the trapped sphere (areal radius `a(t₀) R = 2`). -/
def R₀ : ℝ := 2

def sphereCoord (s : S2) : V :=
  ![t₀, R₀ * (s.1 : EuclideanSpace ℝ (Fin 3)) 0, R₀ * (s.1 : EuclideanSpace ℝ (Fin 3)) 1,
    R₀ * (s.1 : EuclideanSpace ℝ (Fin 3)) 2]

theorem sphereCoord_mem (s : S2) : sphereCoord s ∈ dom := by
  show sphereCoord s 0 < 0
  simp [sphereCoord, t₀]

/-- The coordinate sphere `|x| = 2` at `t = −1`. -/
def embed (s : S2) : FM := ⟨sphereCoord s, sphereCoord_mem s⟩

theorem continuous_S2_val :
    Continuous (fun s : S2 => (s.1 : EuclideanSpace ℝ (Fin 3))) := continuous_subtype_val

theorem continuous_sphereCoord : Continuous sphereCoord := by
  have hv := continuous_S2_val
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul ((continuous_apply (0 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hv))
  · exact continuous_const.mul ((continuous_apply (1 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hv))
  · exact continuous_const.mul ((continuous_apply (2 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hv))

theorem sphereCoord_injective : Function.Injective sphereCoord := by
  intro s t h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [sphereCoord, R₀] at h1 h2 h3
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

/-- The linear part of the ambient embedding `x ↦ (t₀, R₀ x₀, R₀ x₁, R₀ x₂)`. -/
def affL : EuclideanSpace ℝ (Fin 3) →L[ℝ] V :=
  ContinuousLinearMap.pi
    ![0, R₀ • EuclideanSpace.proj (0 : Fin 3), R₀ • EuclideanSpace.proj (1 : Fin 3),
      R₀ • EuclideanSpace.proj (2 : Fin 3)]

theorem affL_apply (x : EuclideanSpace ℝ (Fin 3)) :
    affL x = ![0, R₀ * x 0, R₀ * x 1, R₀ * x 2] := by
  funext i
  fin_cases i <;> simp [affL]

/-- The affine ambient embedding. -/
def affA (x : EuclideanSpace ℝ (Fin 3)) : V := ![t₀, 0, 0, 0] + affL x

theorem affA_contDiff : ContDiff ℝ ω affA :=
  contDiff_const.add affL.contDiff

theorem affA_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt affA affL x :=
  affL.hasFDerivAt.const_add _

theorem sphereCoord_eq (s : S2) : sphereCoord s = affA s.1 := by
  funext i
  fin_cases i <;> simp [sphereCoord, affA, affL_apply]

/-- `embed` on the standard sphere. -/
def embedS (x : Sph) : FM := embed x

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

theorem sa_embed (s : S2) : sa ((embed s).1 0) = 1 := by
  have : (embed s).1 0 = -1 := by simp [embed, sphereCoord, t₀]
  rw [this, sa_neg_one]

theorem embed_spacelike : flrw.Spacelike embed := by
  intro s w hw
  set u := ιd s (Eq2.symm w) with hu
  have hu0 : u ≠ 0 := by
    intro h
    apply hw
    have : Eq2.symm w = 0 := (ιd_injective s) (by rw [← hu, h, map_zero])
    exact Eq2.symm.injective (this.trans (map_zero _).symm)
  suffices key : ∀ X : V, X = affL u → 0 < fG (embed s).1 X X from
    key _ (mfderiv_embed_apply s w)
  rintro X rfl
  have hpos := sumsq_pos_of_ne_zero u hu0
  rw [fG_apply, affL_apply, sa_embed]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, R₀]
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
    refine ⟨trivial, ?_⟩
    linear_combination R₀ * hperp
  · rintro ⟨h0, hperp⟩
    set x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![v 1 / R₀, v 2 / R₀, v 3 / R₀] with hx
    have hxmem : x ∈ (ιd s).range := by
      rw [ιd_range, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [hx, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      simp only [R₀]
      linear_combination hperp / 2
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
    · simp [hx, R₀]; ring
    · simp [hx, R₀]; ring
    · simp [hx, R₀]; ring

end PseudoRiemannian.Penrose.FLRWWitness
