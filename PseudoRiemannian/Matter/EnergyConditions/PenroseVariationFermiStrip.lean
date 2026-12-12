import PseudoRiemannian.Matter.EnergyConditions.PenroseFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiFormula
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationStrip

/-!
# Constructing the screen strips in a null Fermi chart

The initial surface edge contributes its actual coordinate acceleration.
Christoffel symbols vanish on the central curve. Thus the longitudinal
primitive is the affine interpolation of the paired endpoint accelerations.
The fields and test variations away from the ray are constructed here.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {D : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ} (F : D.Fermi a γ T)

/-- Restrict to the open inverse image of the metric domain. -/
noncomputable def strip (j : Fin 2) : Variation 3 4 where
  ambient := A.atlas.chart F.i
  point := fermiMap F.x F.k F.n T (F.p j)
  domain := (fermiMap F.x F.k F.n T (F.p j)) ⁻¹' (A.atlas.chart F.i).domain
  isOpen_domain := (A.atlas.chart F.i).isOpen_domain.preimage
    (fermiMap_smooth F.x F.k F.n T (F.regular j)).continuous
  maps := fun _ h => h

theorem strip_central (j : Fin 2) (t : ℝ) :
    (F.strip j).point ![t,0,0] = F.x + t • F.k :=
  fermiMap_central F.k F.n (F.start j) t

theorem strip_edge (hT : 0 < T) (j : Fin 2) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (A.coord F.i).symm ((F.strip j).point ![0,u,0]) ∈ range L.embed ∧
      (A.coord F.i).symm ((F.strip j).point ![T,u,0]) = γ T := by
  have ht : Tendsto (fun u => T * u) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => T * u) (𝓝 0) (𝓝 (T * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rwa [mul_zero] at h
  filter_upwards [ht.eventually (F.edge j)] with u hu
  constructor
  · have he : (F.strip j).point ![0,u,0] = F.p j (T*u) := by
      change fermiMap _ _ _ _ _ _ = _
      simp [fermiMap]
    rwa [he]
  · have he : (F.strip j).point ![T,u,0] = F.x + T • F.k := by
      change fermiMap _ _ _ _ _ _ = _
      simp [fermiMap, div_self hT.ne']
    rw [he, ← F.straight T (right_mem_Icc.mpr hT.le)]
    exact (A.coord F.i).left_inv (F.inside T (right_mem_Icc.mpr hT.le))

private theorem tangents (hT : 0 < T) (j : Fin 2) (t : ℝ) :
    (F.strip j).vel 0 ![t,0,0] = F.k ∧
    (F.strip j).vel 1 ![t,0,0] = (T - t) • F.E j ∧
    (F.strip j).vel 2 ![t,0,0] = F.n := by
  exact ⟨funext (fermiMap_0 F.k F.n hT (F.regular j) (F.start j) (F.tangent j) (F.second j) t),
    funext (fermiMap_1 F.k F.n hT (F.regular j) (F.start j) (F.tangent j) (F.second j) t),
    funext (fermiMap_2 F.k F.n hT (F.regular j) (F.start j) (F.tangent j) (F.second j) t)⟩

private theorem acceleration (hT : 0 < T) (j : Fin 2) (t : ℝ)
    (hΓ : ∀ α μ ν, (A.atlas.chart F.i).christoffel α μ ν (F.x + t • F.k) = 0) :
    (F.strip j).D 0 ((F.strip j).vel 0) ![t,0,0] = 0 ∧
    (F.strip j).D 0 ((F.strip j).vel 1) ![t,0,0] = (-1 : ℝ) • F.E j ∧
    (F.strip j).D 1 ((F.strip j).vel 1) ![t,0,0] = ((1-t/T)*T^2) • F.acc j := by
  have hΓ' : ∀ α μ ν, (F.strip j).ambient.christoffel α μ ν
      ((F.strip j).point ![t,0,0]) = 0 := by rw [F.strip_central]; exact hΓ
  have he (i l : Fin 3) (μ : Fin 4) :
      (F.strip j).D i ((F.strip j).vel l) ![t,0,0] μ =
      partialDeriv i (partialDeriv l (fun y => fermiMap F.x F.k F.n T (F.p j) y μ)) ![t,0,0] := by
    simp only [Variation.D, Variation.along, hΓ', zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  refine ⟨funext fun μ => ?_, funext fun μ => ?_, funext fun μ => ?_⟩
  · rw [he]
    exact fermiMap_00 F.k F.n hT (F.regular j) (F.start j) (F.tangent j) (F.second j) t μ
  · rw [he]
    simpa only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] using
      fermiMap_01 F.k F.n hT (F.regular j) (F.start j) (F.tangent j) (F.second j) t μ
  · rw [he]
    exact fermiMap_11 F.k F.n hT (F.regular j) (F.start j) (F.tangent j) (F.second j) t μ

private theorem pairing_at (j : Fin 2) (t : ℝ)
    (hval : (A.atlas.chart F.i).val (F.x + t • F.k) = (A.atlas.chart F.i).val F.x)
    (v w : Fin 4 → ℝ) :
    (F.strip j).ambient.inner ((F.strip j).point ![t,0,0]) v w =
      (A.atlas.chart F.i).inner F.x v w := by
  rw [F.strip_central]
  change (A.atlas.chart F.i).inner _ v w = _
  unfold MetricField.inner
  rw [hval]

theorem strip_profile (hT : 0 < T) (j : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (F.strip j).StripProfile t T (F.tidal j t) (F.primitive j) (F.E j) := by
  obtain ⟨hval,hΓ⟩ := (F.flat t ht).self_of_nhds
  obtain ⟨hk,hv,_⟩ := F.tangents hT j t
  obtain ⟨hgeo,htr,_⟩ := F.acceleration hT j t hΓ
  refine ⟨?_, A.atlas.smooth_chart F.i, ?_, hgeo, ?_, ?_, ?_, ?_, hv, htr, ?_, ?_⟩
  · change (F.strip j).point ![t,0,0] ∈ (A.atlas.chart F.i).domain
    rw [F.strip_central, ← F.straight t ht, ← A.target]
    exact (A.coord F.i).map_source (F.inside t ht)
  · exact fun μ => (contDiff_pi.mp (fermiMap_smooth F.x F.k F.n T (F.regular j)) μ).contDiffOn
  · unfold MetricField.IsNull
    rw [hk, F.pairing_at j t hval]
    exact F.null
  · rw [F.pairing_at j t hval]
    simpa using F.ortho j j
  · rw [hk, F.pairing_at j t hval]
    exact F.perp j
  · rw [hk, F.strip_central]
    rfl
  · filter_upwards [F.flat t ht] with u hu
    unfold Variation.pair
    rw [(F.acceleration hT j u hu.2).2.2, (F.tangents hT j u).1, F.pairing_at j u hu.1]
    exact (A.atlas.chart F.i).inner_smul_left F.x _ (F.acc j) F.k
  · filter_upwards [F.flat t ht] with u hu
    unfold Variation.pair
    rw [(F.tangents hT j u).2.2, (F.tangents hT j u).1, F.pairing_at j u hu.1]
    exact F.pairing

end PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi
