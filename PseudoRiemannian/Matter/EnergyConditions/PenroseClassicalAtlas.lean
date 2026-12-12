import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicObserver
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalFrame

/-! # Time orientation from a timelike reference field -/

namespace PseudoRiemannian

open Set
open scoped ContDiff Matrix Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

namespace MetricField

/-- Signature `(-+++)` at each point. The witnessing bases have no
regularity or orientation requirements. -/
def PointwiseLorentzian (g : MetricField 4) : Prop :=
  ∀ x ∈ g.domain, ∃ C : Mat, C.det ≠ 0 ∧
    ∀ μ ν, g.val x μ ν = ∑ a, sigDiag 3 (-1) a * C a μ * C a ν

variable {g : MetricField 4}

theorem pointwiseLorentzian_of_coframe (e : OrthonormalCoframe 3 g (-1)) :
    g.PointwiseLorentzian :=
  fun x hx => ⟨e.coframe x, e.det_ne_zero x hx, e.metric_eq x hx⟩

/-- The temporal covector associated with a timelike vector, normalized
to have unit timelike dual. -/
noncomputable def observerRow (g : MetricField 4) (x w : V) (μ : Fin 4) : ℝ :=
  -g.inner x (Pi.single μ 1) w / Real.sqrt (-g.inner x w w)

private theorem inner_basis_sum (g : MetricField 4) (x v w : V) :
    (∑ μ, g.inner x (Pi.single μ 1) w * v μ) = g.inner x v w := by
  simp [MetricField.inner, Pi.single_apply, apply_ite, Finset.sum_mul, mul_assoc, mul_comm (w _) (v _)]

private theorem exists_coframe_at (e : OrthonormalCoframe 3 g (-1))
    {x w : V} (hx : x ∈ g.domain) (hw : g.IsTimelike x w) :
    ∃ C : Mat, C.det ≠ 0 ∧
      (∀ μ ν, g.val x μ ν = ∑ a, sigDiag 3 (-1) a * C a μ * C a ν) ∧
      ∀ μ, C 0 μ = g.observerRow x w μ := by
  let t := ∑ μ, e.coframe x 0 μ * w μ
  have ht : t ≠ 0 := by
    intro h
    unfold IsTimelike at hw
    rw [e.inner_eq_frame hx w w, show (∑ μ, e.coframe x 0 μ * w μ) = 0 from h] at hw
    have hn : 0 ≤ ∑ i : Fin 3, (∑ μ, e.coframe x i.succ μ * w μ) *
        (∑ μ, e.coframe x i.succ μ * w μ) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    simp at hw
    exact hw.not_ge hn
  rcases ht.lt_or_gt with hneg | hpos
  · let u := fun μ => (-1 : ℝ) * w μ
    have he (v : V) : g.inner x v u = -g.inner x v w := by
      rw [show g.inner x v u = -1 * g.inner x v w from g.inner_smul_right x (-1) v w,
        neg_one_mul]
    have hu : g.IsTimelike x u := by
      unfold IsTimelike
      rw [he, show g.inner x u w = -1 * g.inner x w w from g.inner_smul_left x (-1) w w]
      simpa [MetricField.IsTimelike] using hw
    have huf : e.IsFutureDirected x u := by
      unfold OrthonormalCoframe.IsFutureDirected
      simp only [u, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
      exact neg_pos.mpr hneg
    obtain ⟨C, hC, hmetric, hrow⟩ := Penrose.SpacetimeAtlas.exists_observer_coframe e
      hx hu huf (1 : Mat) (by simp)
    refine ⟨-C, by simpa [Matrix.det_neg] using hC, ?_, ?_⟩
    · intro μ ν
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hmetric
      rw [hmetric]
      apply Finset.sum_congr rfl
      intro a _
      simp
    · intro μ
      simp only [Matrix.neg_apply, hrow, Matrix.one_mulVec, observerRow, he,
        show g.inner x u w = -g.inner x w w by
          rw [show g.inner x u w = -1 * g.inner x w w from g.inner_smul_left x (-1) w w,
            neg_one_mul],
        neg_neg, neg_div]
  · obtain ⟨C, hC, hmetric, hrow⟩ := Penrose.SpacetimeAtlas.exists_observer_coframe e
      hx hw hpos (1 : Mat) (by simp)
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec] at *
    exact ⟨C, hC, hmetric, hrow⟩

/-- Complete the observer's temporal covector pointwise to an orthonormal
coframe for a metric of Lorentzian signature. -/
theorem PointwiseLorentzian.exists_observer_coframe (hg : g.PointwiseLorentzian)
    (w : V → V) (hw : ∀ x ∈ g.domain, g.IsTimelike x (w x)) :
    ∃ e : OrthonormalCoframe 3 g (-1),
      ∀ x ∈ g.domain, ∀ μ, e.coframe x 0 μ = g.observerRow x (w x) μ := by
  classical
  have hbase (x : V) : ∃ C : Mat, x ∈ g.domain → C.det ≠ 0 ∧
      ∀ μ ν, g.val x μ ν = ∑ a, sigDiag 3 (-1) a * C a μ * C a ν := by
    by_cases hx : x ∈ g.domain
    · obtain ⟨C, hC⟩ := hg x hx
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose B hB using hbase
  let b : OrthonormalCoframe 3 g (-1) :=
    ⟨by norm_num, B, fun x hx => (hB x hx).1, fun x hx => (hB x hx).2⟩
  have hadapt (x : V) : ∃ C : Mat, x ∈ g.domain → C.det ≠ 0 ∧
      (∀ μ ν, g.val x μ ν = ∑ a, sigDiag 3 (-1) a * C a μ * C a ν) ∧
      ∀ μ, C 0 μ = g.observerRow x (w x) μ := by
    by_cases hx : x ∈ g.domain
    · obtain ⟨C, hC⟩ := exists_coframe_at b hx (hw x hx)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose C hC using hadapt
  exact ⟨⟨by norm_num, C, fun x hx => (hC x hx).1, fun x hx => (hC x hx).2.1⟩,
    fun x hx => (hC x hx).2.2⟩

/-- For an adapted time row, the usual pairing with the observer
selects exactly the coframe's future directions. -/
theorem future_iff_observer_inner_neg {x w : V} {e : OrthonormalCoframe 3 g (-1)}
    (hw : g.IsTimelike x w) (hr : ∀ μ, e.coframe x 0 μ = g.observerRow x w μ)
    (v : V) : e.IsFutureDirected x v ↔ g.inner x v w < 0 := by
  unfold OrthonormalCoframe.IsFutureDirected
  simp only [hr, observerRow, div_mul_eq_mul_div, neg_mul, ← Finset.sum_div,
    Finset.sum_neg_distrib]
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (neg_pos.mpr hw)), zero_mul, neg_pos, inner_basis_sum]

theorem continuousOn_observerRow (hg : g.IsSmooth 2) {w : V → V}
    (hw : ContinuousOn w g.domain) (ht : ∀ x ∈ g.domain, g.IsTimelike x (w x))
    (μ : Fin 4) : ContinuousOn (fun x => g.observerRow x (w x) μ) g.domain := by
  have hinner {u v : V → V} (hu : ContinuousOn u g.domain) (hv : ContinuousOn v g.domain) :
      ContinuousOn (fun x => g.inner x (u x) (v x)) g.domain := by
    unfold MetricField.inner
    exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      (((hg a b).continuousOn).mul ((continuous_apply a).comp_continuousOn hu)).mul
        ((continuous_apply b).comp_continuousOn hv)
  exact (hinner continuousOn_const hw).neg.div ((hinner hw hw).neg.sqrt)
    (fun x hx => (Real.sqrt_pos.mpr (neg_pos.mpr (ht x hx))).ne')

end MetricField

namespace MetricAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*}

/-- Chart representatives of a continuous timelike reference vector
field. The transformation law says that they represent one tangent vector. -/
structure TimelikeReference (G : MetricAtlas ι 4) (coord : ι → OpenPartialHomeomorph M V) where
  val : ι → V → V
  continuousOn : ∀ i, ContinuousOn (val i) (G.chart i).domain
  timelike : ∀ i x, x ∈ (G.chart i).domain → (G.chart i).IsTimelike x (val i x)
  change : ∀ i j p, p ∈ (coord i).source → p ∈ (coord j).source →
    jacobian (G.transition i j).toFun (coord i p) *ᵥ val i (coord i p) = val j (coord j p)

end MetricAtlas

namespace Penrose.SpacetimeAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- If a single timelike field belongs to every chart's future cone,
the entire time orientation agrees on overlaps. -/
theorem consistentTimeOrientation_of_reference (W : A.atlas.TimelikeReference A.coord)
    (hf : ∀ i x, x ∈ (A.atlas.chart i).domain → (A.coframe i).IsFutureDirected x (W.val i x)) :
    A.ConsistentTimeOrientation := by
  intro i j p hi hj
  have hxi := A.coord_mem_domain hi
  have hxj := A.coord_mem_domain hj
  obtain ⟨ht, hfuture⟩ := A.localTimelike_future i hxi
  have ht' : (A.atlas.chart j).IsTimelike (A.coord j p)
      (A.tangentChange i j p (A.localTimelike i (A.coord i p))) := by
    simpa only [MetricField.IsTimelike, A.tangentChange_inner hi hj] using ht
  apply (SplitAtlas.future_iff_inner_neg _ hxj ht' (W.timelike j _ hxj) (hf j _ hxj)).mpr
  have hW : A.tangentChange i j p (W.val i (A.coord i p)) = W.val j (A.coord j p) :=
    W.change i j p hi hj
  rw [← hW, A.tangentChange_inner hi hj]
  exact (SplitAtlas.future_iff_inner_neg _ hxi ht (W.timelike i _ hxi) (hf i _ hxi)).mp hfuture

/-- For the smooth covering atlas and continuous temporal covectors used
in Penrose's theorem, overlap consistency is equivalent to admitting a
common future timelike reference. -/
theorem consistentTimeOrientation_iff_reference [ChartedSpace V M]
    [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M] [SecondCountableTopology M]
    (hs : A.SmoothCover) (hc : A.ContinuousTimeCoframe) :
    A.ConsistentTimeOrientation ↔
      ∃ W : A.atlas.TimelikeReference A.coord,
        ∀ i x, x ∈ (A.atlas.chart i).domain → (A.coframe i).IsFutureDirected x (W.val i x) := by
  refine ⟨fun ho => ?_, fun ⟨W, hW⟩ => A.consistentTimeOrientation_of_reference W hW⟩
  obtain ⟨W⟩ := A.exists_observer hs ho hc
  exact ⟨⟨W.val, fun i => (W.contDiffOn i).continuousOn, fun i x hx => (W.future i x hx).1,
    W.change⟩, fun i x hx => (W.future i x hx).2⟩

end Penrose.SpacetimeAtlas

namespace MetricAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  (G : MetricAtlas ι 4) (coord : ι → OpenPartialHomeomorph M V)
  (cover : ∀ p, ∃ i, p ∈ (coord i).source)
  (target : ∀ i, (coord i).target = (G.chart i).domain)
  (overlap : ∀ i j p, p ∈ (coord i).source → p ∈ (coord j).source →
    coord i p ∈ (G.transition i j).overlap)
  (change : ∀ i j p, p ∈ (coord i).source → p ∈ (coord j).source →
    (G.transition i j).toFun (coord i p) = coord j p)
  (lorentz : ∀ i, (G.chart i).PointwiseLorentzian)
  (W : G.TimelikeReference coord)

/-- Equip a Lorentzian metric atlas with the time orientation selected by
a continuous timelike vector field. The spatial rows are chosen pointwise. -/
noncomputable def withTimeOrientation : Penrose.SpacetimeAtlas M ι where
  atlas := G
  coord := coord
  cover := cover
  target := target
  overlap := overlap
  change := change
  coframe i := ((lorentz i).exists_observer_coframe (W.val i) (W.timelike i)).choose

theorem withTimeOrientation_row (i : ι) {x : V} (hx : x ∈ (G.chart i).domain) (μ : Fin 4) :
    ((G.withTimeOrientation coord cover target overlap change lorentz W).coframe i).coframe x 0 μ =
      (G.chart i).observerRow x (W.val i x) μ :=
  ((lorentz i).exists_observer_coframe (W.val i) (W.timelike i)).choose_spec x hx μ

theorem withTimeOrientation_future_iff (i : ι) {x : V} (hx : x ∈ (G.chart i).domain) (v : V) :
    ((G.withTimeOrientation coord cover target overlap change lorentz W).coframe i).IsFutureDirected x v ↔
      (G.chart i).inner x v (W.val i x) < 0 :=
  MetricField.future_iff_observer_inner_neg (W.timelike i x hx)
    (G.withTimeOrientation_row coord cover target overlap change lorentz W i hx) v

theorem withTimeOrientation_continuous :
    (G.withTimeOrientation coord cover target overlap change lorentz W).ContinuousTimeCoframe := by
  intro i μ
  apply ((G.chart i).continuousOn_observerRow (G.smooth_chart i) (W.continuousOn i)
    (W.timelike i) μ).congr
  exact fun x hx => G.withTimeOrientation_row coord cover target overlap change lorentz W i hx μ

theorem withTimeOrientation_consistent :
    (G.withTimeOrientation coord cover target overlap change lorentz W).ConsistentTimeOrientation := by
  apply (G.withTimeOrientation coord cover target overlap change lorentz W)
    |>.consistentTimeOrientation_of_reference W
  intro i x hx
  exact (G.withTimeOrientation_future_iff coord cover target overlap change lorentz W i hx _).mpr
    (W.timelike i x hx)

end MetricAtlas

namespace Penrose

local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (e : OpenPartialHomeomorph M V) (W : ∀ p : M, TangentSpace I p)

/-- Coordinate components of a section of the tangent bundle. -/
noncomputable def tangentSectionCoordinates (x : V) : V :=
  mfderiv I I e (e.symm x) (W (e.symm x))

theorem continuousOn_tangentSectionCoordinates
    (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    (hW : Continuous (fun p => (⟨p, W p⟩ : TangentBundle I M))) :
    ContinuousOn (tangentSectionCoordinates e W) e.target := by
  intro x hx
  let s : M → TangentBundle I M := fun p => ⟨p, W p⟩
  have hd : ContMDiffAt I I ∞ e (e.symm x) :=
    contMDiffAt_of_mem_maximalAtlas he (e.map_target hx)
  have ht : ContinuousAt (tangentMap I I e) (s (e.symm x)) :=
    hd.continuousAt_tangentMap (x₀ := s (e.symm x)) (by simp)
  have hc : ContinuousAt (fun p => tangentMap I I e (s p)) (e.symm x) := ht.comp hW.continuousAt
  have hproj : Continuous (fun z : TangentBundle I V => (z.2 : V)) := by
    change Continuous (Prod.snd ∘ tangentBundleModelSpaceHomeomorph I)
    exact continuous_snd.comp (tangentBundleModelSpaceHomeomorph I).continuous
  exact (hproj.continuousAt.comp hc).comp_continuousWithinAt (e.continuousOn_symm x hx)

omit [IsManifold I ∞ M] in
theorem lift_tangentSectionCoordinates
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {x : V} (hx : x ∈ e.target) :
    mfderiv I I e.symm x (tangentSectionCoordinates e W x) = W (e.symm x) := by
  have hd : e.MDifferentiable I I :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hcomp := DFunLike.congr_fun (hd.symm_comp_deriv (e.map_target hx)) (W (e.symm x))
  rwa [e.right_inv hx] at hcomp

end Penrose

end PseudoRiemannian
