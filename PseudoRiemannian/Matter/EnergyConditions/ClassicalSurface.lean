import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicReparam
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicTrace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Embedded spacelike surfaces in arbitrary local coordinates -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set
open scoped Topology ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- A spacelike embedded surface given in arbitrary local parameters. The
surface is regular through order two on each patch and through order three at
its centre. Compactness and nonemptiness are imposed at the theorem entry point. -/
structure EmbeddedSpacelikeSurface (S : Type*) [TopologicalSpace S] where
  embed : S → M
  embedding : Topology.IsEmbedding embed
  index : S → ι
  patch : S → OpenPartialHomeomorph S B
  centre : ∀ s, s ∈ (patch s).source
  inside : ∀ s, MapsTo embed (patch s).source (A.coord (index s)).source
  regular : ∀ s, ContDiffOn ℝ 2 (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s).target
  regularThree : ∀ s, ContDiffAt ℝ 3 (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s s)
  spacelike : ∀ s w, w ≠ 0 →
    let D := fderiv ℝ (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s s)
    0 < (A.atlas.chart (index s)).inner (A.coord (index s) (embed s)) (D w) (D w)

namespace EmbeddedSpacelikeSurface

variable {A} {S : Type*} [TopologicalSpace S] (L : A.EmbeddedSpacelikeSurface S)

noncomputable def param (s : S) : B → V :=
  A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm

noncomputable def point (s : S) : V := A.coord (L.index s) (L.embed s)

theorem point_mem (s : S) : L.point s ∈ (A.atlas.chart (L.index s)).domain := by
  rw [← A.target]
  exact (A.coord _).map_source (L.inside s (L.centre s))

theorem param_centre (s : S) : L.param s (L.patch s s) = L.point s := by
  simp only [param, point, Function.comp_apply, (L.patch s).left_inv (L.centre s)]

/-- The induced positive definite form on parameter tangent vectors. -/
noncomputable def induced (s : S) : LinearMap.BilinForm ℝ B :=
  let g := A.atlas.chart (L.index s)
  let x := L.point s
  let D := fderiv ℝ (L.param s) (L.patch s s)
  LinearMap.mk₂ ℝ (fun v w => g.inner x (D v) (D w))
    (fun v w z => by rw [map_add]; exact g.inner_add_left x (D v) (D w) (D z))
    (fun r v w => by rw [map_smul]; exact g.inner_smul_left x r (D v) (D w))
    (fun v w z => by rw [map_add]; exact g.inner_add_right x (D v) (D w) (D z))
    (fun r v w => by rw [map_smul]; exact g.inner_smul_right x r (D v) (D w))

private theorem induced_symm (s : S) : (L.induced s).IsSymm :=
  ⟨fun _ _ => (A.atlas.chart (L.index s)).inner_symm (L.point_mem s) _ _⟩

private theorem induced_pos (s : S) (w : B) (hw : w ≠ 0) : 0 < L.induced s w w :=
  L.spacelike s w hw

theorem patchGramDet_pos (s : S) :
    0 < patchGramDet (A.atlas.chart (L.index s)) (L.param s) (L.patch s s) := by
  let G := L.induced s
  let e₀ : B := Pi.single 0 1
  let e₁ : B := Pi.single 1 1
  let a := G e₀ e₀
  let b := G e₀ e₁
  let d := G e₁ e₁
  let w := e₁ - (b / a) • e₀
  have ha : 0 < a := L.induced_pos s e₀ (by simp [e₀])
  have hw : w ≠ 0 := by
    intro h
    have h₁ := congrFun h (1 : Fin 2)
    simp [w, e₀, e₁] at h₁
  have h := L.induced_pos s w hw
  have hquad : G w w = d - b ^ 2 / a := by
    simp only [w, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show G e₁ e₀ = b from (L.induced_symm s).eq e₁ e₀]
    change d - b / a * b - (b / a * (b - b / a * a)) = _
    field_simp [ha.ne']
    ring
  change 0 < G w w at h
  rw [hquad] at h
  rw [patchGramDet, L.param_centre]
  change 0 < a * d - b ^ 2
  convert mul_pos ha h using 1
  field_simp [ha.ne']

private theorem exists_frameChange (s : S) :
    ∃ E : B ≃L[ℝ] B, ∀ i j : Fin 2,
      L.induced s (E (Pi.single i 1)) (E (Pi.single j 1)) = if i = j then 1 else 0 := by
  let G := L.induced s
  have hs : G.IsSymm := L.induced_symm s
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hs)
  let k := finCongr (Module.finrank_fin_fun ℝ (n := 2)).symm
  have hpos (i : Fin (Module.finrank ℝ B)) : 0 < G (b i) (b i) :=
    L.induced_pos s (b i) (b.ne_zero i)
  let c (i : Fin (Module.finrank ℝ B)) := (Real.sqrt (G (b i) (b i)))⁻¹
  have hc (i : Fin (Module.finrank ℝ B)) : IsUnit (c i) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 (hpos i)).ne')
  let e := (Pi.basisFun ℝ (Fin 2)).equiv (b.isUnitSMul hc) k
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have he (i : Fin 2) : e (Pi.single i 1) = c (k i) • b (k i) := by
    rw [← Pi.basisFun_apply, Module.Basis.equiv_apply, Module.Basis.isUnitSMul_apply]
  intro i j
  change G (e (Pi.single i 1)) (e (Pi.single j 1)) = _
  rw [he, he, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst j
    rw [← mul_assoc, ← sq, show c (k i) ^ 2 = (G (b (k i)) (b (k i)))⁻¹ by
      rw [show c (k i) = _ from rfl, inv_pow, Real.sq_sqrt (hpos (k i)).le],
      inv_mul_cancel₀ (hpos (k i)).ne']
  · rw [hb (k.injective.ne hij), mul_zero, mul_zero]

/-- Linear conversion from orthonormal parameters to the original parameters. -/
noncomputable def frameChange (s : S) : B ≃L[ℝ] B := (L.exists_frameChange s).choose

theorem frameChange_orthonormal (s : S) (i j : Fin 2) :
    L.induced s (L.frameChange s (Pi.single i 1)) (L.frameChange s (Pi.single j 1)) =
      if i = j then 1 else 0 := (L.exists_frameChange s).choose_spec i j

private noncomputable def orthonormalPatch (s : S) : OpenPartialHomeomorph S B :=
  (L.patch s).transHomeomorph (L.frameChange s).symm.toHomeomorph

private theorem orthonormalPatch_source (s : S) :
    (L.orthonormalPatch s).source = (L.patch s).source := rfl

private theorem orthonormalPatch_param (s : S) :
    A.coord (L.index s) ∘ L.embed ∘ (L.orthonormalPatch s).symm =
      L.param s ∘ L.frameChange s := rfl

private theorem orthonormalPatch_centre (s : S) :
    L.frameChange s (L.orthonormalPatch s s) = L.patch s s :=
  (L.frameChange s).apply_symm_apply _

private theorem orthonormalPatch_fderiv (s : S) :
    fderiv ℝ (L.param s ∘ L.frameChange s) (L.orthonormalPatch s s) =
      (fderiv ℝ (L.param s) (L.patch s s)).comp (L.frameChange s : B →L[ℝ] B) := by
  have hd : DifferentiableAt ℝ (L.param s) (L.frameChange s (L.orthonormalPatch s s)) := by
    rw [L.orthonormalPatch_centre]
    exact (L.regularThree s).differentiableAt (by norm_num)
  rw [fderiv_comp _ hd (L.frameChange s).differentiableAt, L.orthonormalPatch_centre]
  exact congrArg _ (L.frameChange s).fderiv

/-- Orthonormalize the parameter basis while preserving the embedding. -/
noncomputable def toEventSurface : A.EventSurface S where
  embed := L.embed
  embedding := L.embedding
  index := L.index
  patch := L.orthonormalPatch
  centre s := by simpa only [L.orthonormalPatch_source] using L.centre s
  inside s := by simpa only [L.orthonormalPatch_source] using L.inside s
  regular s := by
    rw [L.orthonormalPatch_param]
    exact (L.regular s).comp (L.frameChange s : B →L[ℝ] B).contDiff.contDiffOn
      (fun _ h => h)
  regularThree s := by
    rw [L.orthonormalPatch_param]
    have h : ContDiffAt ℝ 3 (L.param s) (L.frameChange s (L.orthonormalPatch s s)) := by
      rw [L.orthonormalPatch_centre]
      exact L.regularThree s
    exact h.comp _ (L.frameChange s : B →L[ℝ] B).contDiff.contDiffAt
  orthonormal s := by
    dsimp only
    rw [L.orthonormalPatch_param, L.orthonormalPatch_fderiv]
    exact L.frameChange_orthonormal s

theorem frameChange_centre (s : S) :
    L.frameChange s (L.toEventSurface.patch s s) = L.patch s s :=
  L.orthonormalPatch_centre s

theorem toEventSurface_param (s : S) :
    L.toEventSurface.param s = L.param s ∘ L.frameChange s :=
  L.orthonormalPatch_param s

theorem toEventSurface_patch_symm (s : S) (u : B) :
    (L.toEventSurface.patch s).symm u = (L.patch s).symm (L.frameChange s u) := rfl

theorem toEventSurface_fderiv (s : S) :
    fderiv ℝ (L.toEventSurface.param s) (L.toEventSurface.patch s s) =
      (fderiv ℝ (L.param s) (L.patch s s)).comp (L.frameChange s : B →L[ℝ] B) := by
  rw [L.toEventSurface_param]
  exact L.orthonormalPatch_fderiv s

theorem toEventSurface_tangent (s : S) (i : Fin 2) :
    L.toEventSurface.tangent s s i =
      fderiv ℝ (L.param s) (L.patch s s) (L.frameChange s (Pi.single i 1)) :=
  DFunLike.congr_fun (L.toEventSurface_fderiv s) (Pi.single i 1)

/-- The linear coordinate change preserves the normal space at the centre. -/
theorem toEventSurface_normal_iff (s : S) (v : V) :
    (∀ i, (A.atlas.chart (L.index s)).inner (L.point s) v (L.toEventSurface.tangent s s i) = 0) ↔
      ∀ w, (A.atlas.chart (L.index s)).inner (L.point s) v
        (fderiv ℝ (L.param s) (L.patch s s) w) = 0 := by
  let g := A.atlas.chart (L.index s)
  let x := L.point s
  let D := fderiv ℝ (L.param s) (L.patch s s)
  let E := L.frameChange s
  let ℓ : B →ₗ[ℝ] ℝ :=
    { toFun := fun w => g.inner x v (D w)
      map_add' := fun u w => by rw [map_add]; exact g.inner_add_right x v (D u) (D w)
      map_smul' := fun r w => by rw [map_smul]; exact g.inner_smul_right x r v (D w) }
  simp only [L.toEventSurface_tangent]
  change (∀ i, ℓ (E (Pi.single i 1)) = 0) ↔ ∀ w, ℓ w = 0
  refine ⟨fun h w => ?_, fun h i => h _⟩
  have hzero : ℓ.comp E.toLinearEquiv.toLinearMap = 0 := (Pi.basisFun ℝ (Fin 2)).ext fun i => by
    rw [Pi.basisFun_apply]
    exact h i
  have hw : ℓ (E (E.symm w)) = 0 := DFunLike.congr_fun hzero (E.symm w)
  simpa only [E.apply_symm_apply] using hw

section Manifold

local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable [ChartedSpace V M] [ChartedSpace B S] [IsManifold Iₛ 3 S]

/-- Build the surface patches from a C³ embedding of a two-manifold. The
spacelike condition is positivity on nonzero manifold tangents in one smooth
ambient chart at each event of the surface. -/
noncomputable def ofManifold (embed : S → M) (he : Topology.IsEmbedding embed)
    (hr : ContMDiff Iₛ Iₘ 3 embed)
    (hg : ∀ s, ∃ i, embed s ∈ (A.coord i).source ∧
      A.coord i ∈ IsManifold.maximalAtlas Iₘ ∞ M ∧
      ∀ w : TangentSpace Iₛ s, w ≠ 0 →
        let v := mfderiv Iₛ Iₘ (A.coord i ∘ embed) s w
        0 < (A.atlas.chart i).inner (A.coord i (embed s)) v v) :
    A.EmbeddedSpacelikeSurface S := by
  choose i hi hchart hspace using hg
  let p (s : S) := (chartAt B s).restrOpen (embed ⁻¹' (A.coord (i s)).source)
    ((A.coord (i s)).open_source.preimage he.continuous)
  have hc (s : S) : s ∈ (p s).source := ⟨mem_chart_source B s, hi s⟩
  have hinside (s : S) : MapsTo embed (p s).source (A.coord (i s)).source :=
    fun _ h => h.2
  have hregular (s : S) :
      ContDiffOn ℝ 3 (A.coord (i s) ∘ embed ∘ (p s).symm) (p s).target := by
    have hA : ContMDiffOn Iₘ Iₘ 3 (A.coord (i s)) (A.coord (i s)).source :=
      (contMDiffOn_of_mem_maximalAtlas (hchart s)).of_le (by simp)
    have hB : ContMDiffOn Iₛ Iₛ 3 (p s).symm (p s).target := by
      apply (contMDiffOn_chart_symm (I := Iₛ) (x := s)).mono
      exact fun _ h => h.1
    exact (hA.comp (hr.comp_contMDiffOn hB)
      (fun _ h => hinside s ((p s).map_target h))).contDiffOn
  refine
    { embed := embed
      embedding := he
      index := i
      patch := p
      centre := hc
      inside := hinside
      regular := fun s => (hregular s).of_le (by norm_num)
      regularThree := fun s => (hregular s).contDiffAt
        ((p s).open_target.mem_nhds ((p s).map_source (hc s)))
      spacelike := ?_ }
  intro s w hw
  have hA : ContMDiffAt Iₘ Iₘ 3 (A.coord (i s)) (embed s) :=
    (contMDiffAt_of_mem_maximalAtlas (hchart s) (hi s)).of_le (by simp)
  have hD := ((hA.comp s hr.contMDiffAt).mdifferentiableAt (by norm_num)).hasMFDerivAt.2
  have hDer : fderiv ℝ (A.coord (i s) ∘ embed ∘ (p s).symm) (p s s) =
      mfderiv Iₛ Iₘ (A.coord (i s) ∘ embed) s := by
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at hD
    exact hD.fderiv
  rw [hDer]
  exact hspace s w hw

end Manifold

end EmbeddedSpacelikeSurface
end PseudoRiemannian.Penrose.SpacetimeAtlas
