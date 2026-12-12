import PseudoRiemannian.Matter.EnergyConditions.PenroseSurface

/-!
# Initial normal fields for the scalar index comparison

Only derivatives along the surface are used. No normal field off the
surface, geodesic congruence or closed metric dual is required. When
affine extensions are available the two traces agree by the chain rule.
-/

namespace PseudoRiemannian.Penrose.Surface

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

/-- At each centre s the fields are given along its surface patch, in
the ambient coordinates selected at s. Normalization is local. -/
structure InitialNormals (L : Surface A S) where
  field : S → Bool → S → V
  diff : ∀ s b ρ, DifferentiableAt ℝ
    (fun u => field s b ((L.patch s).symm u) ρ) (L.patch s s)
  null : ∀ s b y, y ∈ (L.patch s).source →
    (A.atlas.chart (L.index s)).IsNull (A.coord (L.index s) (L.embed y)) (field s b y)
  future : ∀ s b, (A.coframe (L.index s)).IsFutureDirected (L.point s) (field s b s)
  nonzero : ∀ s b, field s b s ≠ 0
  transverse : ∀ s b, (A.atlas.chart (L.index s)).inner (L.point s)
    (field s b s) (field s (!b) s) < 0
  normal : ∀ s b y, y ∈ (L.patch s).source → ∀ i,
    let z := A.coord (L.index s) (L.embed y)
    (A.atlas.chart (L.index s)).inner z (field s b y) (L.tangent s y i) = 0

namespace InitialNormals

variable (I : InitialNormals L)

noncomputable def data : NullData A (S × Bool) where
  start a := L.embed a.1
  index a := L.index a.1
  vel a := I.field a.1 a.2 a.1
  source a := L.inside a.1 (L.centre a.1)
  nonzero a := I.nonzero a.1 a.2
  future a := I.future a.1 a.2
  null a := I.null a.1 a.2 a.1 (L.centre a.1)

/-- Pullback covariant derivative in one of the two surface directions. -/
noncomputable def along (a : S × Bool) (i : Fin 2) (ρ : Fin 4) : ℝ :=
  partialDeriv i (fun u => I.field a.1 a.2 ((L.patch a.1).symm u) ρ) (L.patch a.1 a.1) +
    ∑ μ : Fin 4, L.tangent a.1 a.1 i μ *
      ∑ σ : Fin 4, (A.atlas.chart (L.index a.1)).christoffel ρ μ σ (L.point a.1) *
        I.field a.1 a.2 a.1 σ

/-- Trace in the orthonormal surface basis at the centre. -/
noncomputable def expansion (a : S × Bool) : ℝ :=
  ∑ i : Fin 2, (A.atlas.chart (L.index a.1)).inner (L.point a.1)
    (I.along a i) (L.tangent a.1 a.1 i)

end InitialNormals

private theorem patch_diff (s : S) :
    DifferentiableAt ℝ (A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm)
      (L.patch s s) :=
  ((L.regular s).contDiffAt ((L.patch s).open_target.mem_nhds
    ((L.patch s).map_source (L.centre s)))).differentiableAt (by norm_num)

private theorem restrict_diff (D : L.Normals) (s : S) (b : Bool) (ρ : Fin 4) :
    DifferentiableAt ℝ (fun z => D.field s b z ρ)
      ((A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm) (L.patch s s)) := by
  simp only [Function.comp_apply, (L.patch s).left_inv (L.centre s)]
  exact differentiableAt_of_contDiffOn (A.atlas.chart (L.index s)).isOpen_domain
    (L.point_mem s) (by norm_num) ((D.affine s b).smooth ρ)

/-- Restrict the stronger optical data to the embedded surface. -/
noncomputable def Normals.initial (D : L.Normals) : L.InitialNormals where
  field s b y := D.field s b (A.coord (L.index s) (L.embed y))
  diff s b ρ := (restrict_diff D s b ρ).comp _ (patch_diff (L := L) s)
  null s b y hy := (D.affine s b).null _ (by
    rw [← A.target]; exact (A.coord _).map_source (L.inside s hy))
  future := D.future
  nonzero s b := (D.affine s b).nonvanishing _ (L.point_mem s)
  transverse := D.transverse
  normal := D.normal

theorem Normals.initial_data (D : L.Normals) : D.initial.data = D.data := rfl

/-- Tangential differentiation commutes with restriction to the surface. -/
theorem Normals.initial_along (D : L.Normals) (s : S) (b : Bool) (i : Fin 2) (ρ : Fin 4) :
    D.initial.along (s,b) i ρ = ∑ μ : Fin 4, L.tangent s s i μ *
      (A.atlas.chart (L.index s)).covDerivVector (D.field s b) μ ρ (L.point s) := by
  let F := A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm
  let k := fun z => D.field s b z ρ
  have he : F (L.patch s s) = L.point s := by
    simp only [F, Function.comp_apply, (L.patch s).left_inv (L.centre s), point]
  simp only [InitialNormals.along, initial, MetricField.covDerivVector, mul_add,
    Finset.sum_add_distrib]
  congr 1
  change fderiv ℝ (k ∘ F) (L.patch s s) (Pi.single i 1) = _
  rw [fderiv_comp _ (restrict_diff D s b ρ : DifferentiableAt ℝ k (F (L.patch s s)))
    (patch_diff (L := L) s : DifferentiableAt ℝ F _), ContinuousLinearMap.comp_apply]
  change fderiv ℝ k (F (L.patch s s)) (L.tangent s s i) = _
  rw [he]
  have hv : L.tangent s s i = ∑ μ : Fin 4, L.tangent s s i μ • Pi.single μ (1 : ℝ) := by
    ext μ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl

theorem Normals.initial_expansion (D : L.Normals) (a : S × Bool) :
    D.initial.expansion a = D.expansion a := by
  rcases a with ⟨s,b⟩
  unfold InitialNormals.expansion Normals.expansion
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show D.initial.along (s,b) i = _ from funext (D.initial_along s b i)]

end PseudoRiemannian.Penrose.Surface
