import PseudoRiemannian.Solutions.PPWave
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/-!
# Scalar curvature invariants are blind to pp-waves; the tidal tensor is not (Programme J, J-03)

For a covariant 4-tensor `T` and a matrix `B` (whose columns are the images of the coordinate
basis vectors), `tensorPullback4 B T` is the pulled-back tensor
`(B^* T)_{abcd} = ∑ B^i_a B^j_b B^k_c B^l_d T_{ijkl}`.

A *proper curvature invariant* of a metric value `g` (a symmetric matrix) is any function `I` of a
covariant 4-tensor that is unchanged by pull-back along every `B` with `Bᵀ g B = g` and
`det B = 1`. Every polynomial scalar built by full contraction of copies of `R_{abcd}` with
`g^{ab}` and the volume form `ε_{abcd}` (Kretschmann `K`, Pontryagin `P`, Weyl cubic invariants,
…) is of this form, so the hypothesis below is weaker than "polynomial invariant". (That inclusion
is standard tensor algebra, stated here in prose in general. One non-constant instance is proved:
the Kretschmann-type full contraction `kretschmannContraction g⁻¹ T = T_abcd T^abcd`, indices
raised with `g⁻¹`, is a proper invariant for every invertible `g`
(`isProperCurvatureInvariant_kretschmannContraction`), so the class is not vacuous.)

## Main results

* `curvatureInvariant_eq_of_mem_orbitClosure` (abstract): if `0` lies in the closure of the orbit
  of `R` under proper isometries of `g`, then every proper invariant continuous at `0` satisfies
  `I R = I 0`: `R` cannot be told apart from the zero (flat) curvature tensor.
  `curvatureInvariant_eq_of_scaling` is the special case where every `s • R`, `s > 0`, is in
  the orbit.
* `isProperCurvatureInvariant_kretschmannContraction`: `T_abcd T^abcd` (indices raised with
  `g⁻¹`) is a proper invariant of every invertible `g`; `ppWave_kretschmannContraction_eq_zero`:
  it vanishes on every `C²` pp-wave.
* `ppWave_riemannLower`: closed form of `R_{abcd}` for `ppWave H` (any `C²` profile).
* `ppWave_boost_isometry`, `ppWave_boost_det`, `ppWave_boost_pullback_riemann`: the null boost
  `e_u ↦ s e_u + H(1 − s²)/(2s) e_v`, `e_v ↦ e_v / s` is a proper isometry of the metric at `p`
  and rescales the curvature tensor by `s²`.
* `ppWave_curvatureInvariant_eq_zero_tensor`: for **every** `C²` profile `H` and point `p`, every
  proper curvature invariant of `g_p` continuous at `0` takes the same value on `R_p` as on `0`.
* `ppWave_tidal`, `planeWave_tidal_22`: yet the tidal (geodesic-deviation) tensor
  `E_ij = R_{i a j b} u^a u^b` of the unit timelike observer `u` is `−½ ∂_i ∂_j H`; for the
  plus-polarised plane wave `E_xx = −A(u) ≠ 0` wherever `A(u) ≠ 0`;
  `ppWave_tidal_eq_zero_of_not_transverse`: the other components vanish.
* `planeWave_invariants_blind_tidal_not`: the combined statement.

## Scope

Only invariants of the curvature tensor at one point are covered (no derivatives `∇ᵏR`): the
boost argument extends to them because `∇ᵏR` also has strictly negative boost weight for
pp-waves (Pravda–Pravdová–Coley–Milson 2002), but that is not formalised here. The converse
(Hervik 2011: a Lorentzian curvature tensor whose invariants agree with those of `0` lies in the
closure of the boost orbit of `0`, for polynomial invariants) is not formalised either.
The tidal tensor `E` below is the electric part of Riemann; it equals the electric Weyl tensor
only in vacuum (`∂²H` trace-free), e.g. for the plane wave.
-/

namespace PseudoRiemannian

open Filter Topology
open scoped Matrix Kronecker

variable {n : ℕ}

/-! ## Abstract invariance lemma -/

/-- Pull-back of a covariant 4-tensor along the linear map with matrix `B`. -/
def tensorPullback4 (B : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun a b c d => ∑ i, ∑ j, ∑ k, ∑ l, B i a * B j b * B k c * B l d * T i j k l

/-- `I` is a proper curvature invariant of the metric value `g`: invariant under pull-back by
every `B` with `Bᵀ g B = g` and `det B = 1`. -/
def IsProperCurvatureInvariant (g : Matrix (Fin n) (Fin n) ℝ)
    (I : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ * g * B = g → B.det = 1 →
    ∀ T, I (tensorPullback4 B T) = I T

/-- **Invariants cannot see a curvature tensor whose orbit closure contains zero.** If every
neighbourhood of `0` contains a proper-isometric pull-back of `R`, then any proper curvature
invariant of `g` that is continuous at `0` takes the same value on `R` as on `0`. -/
theorem curvatureInvariant_eq_of_mem_orbitClosure {g : Matrix (Fin n) (Fin n) ℝ}
    {I : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ} (hI : IsProperCurvatureInvariant g I)
    (hc : ContinuousAt I 0) {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (horb : ∀ U ∈ 𝓝 (0 : Fin n → Fin n → Fin n → Fin n → ℝ), ∃ B : Matrix (Fin n) (Fin n) ℝ,
      Bᵀ * g * B = g ∧ B.det = 1 ∧ tensorPullback4 B R ∈ U) :
    I R = I 0 := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨B, hB, hdet, hmem⟩ := horb _ (hc.preimage_mem_nhds (Metric.ball_mem_nhds (I 0) hε))
  rw [← hI B hB hdet R]
  exact (Metric.mem_ball.mp hmem).le

/-- Exact-scaling special case of `curvatureInvariant_eq_of_mem_orbitClosure`: if every positive
rescaling `s • R` is a proper-isometric pull-back of `R`, then any proper curvature invariant of
`g` that is continuous at `0` takes the same value on `R` as on `0`. -/
theorem curvatureInvariant_eq_of_scaling {g : Matrix (Fin n) (Fin n) ℝ}
    {I : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ} (hI : IsProperCurvatureInvariant g I)
    (hc : ContinuousAt I 0) {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hscale : ∀ s : ℝ, 0 < s → ∃ B : Matrix (Fin n) (Fin n) ℝ,
      Bᵀ * g * B = g ∧ B.det = 1 ∧ tensorPullback4 B R = s • R) :
    I R = I 0 := by
  refine curvatureInvariant_eq_of_mem_orbitClosure hI hc fun U hU => ?_
  -- `s • R → 0` as `s → 0⁺`
  have hlim : Tendsto (fun s : ℝ => s • R) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s • R) (𝓝 0) (𝓝 ((0 : ℝ) • R)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsU, hs⟩ := ((hlim.eventually hU).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB, hdet, hpull⟩ := hscale s hs
  exact ⟨B, hB, hdet, hpull ▸ hsU⟩

/-! ## A non-constant proper invariant: the Kretschmann-type contraction -/

/-- A covariant 4-tensor as a matrix on index pairs, `(ab), (cd) ↦ T_abcd`. -/
def pairMatrix (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  fun P Q => T P.1 P.2 Q.1 Q.2

/-- The full contraction `G^{aa'} G^{bb'} G^{cc'} G^{dd'} T_abcd T_a'b'c'd'`, written as
`tr(T̃ᵀ (G⊗G) T̃ (G⊗G)ᵀ)` with `T̃ = pairMatrix T`. With `G = g⁻¹` this is `T_abcd T^abcd`, the
Kretschmann scalar when `T` is the Riemann tensor. -/
noncomputable def kretschmannContraction (G : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  Matrix.trace ((pairMatrix T)ᵀ * (G ⊗ₖ G) * pairMatrix T * (G ⊗ₖ G)ᵀ)

/-- Pull-back acts on `pairMatrix` by congruence with `B ⊗ B`. -/
theorem pairMatrix_tensorPullback4 (B : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    pairMatrix (tensorPullback4 B T) = (B ⊗ₖ B)ᵀ * pairMatrix T * (B ⊗ₖ B) := by
  rw [Matrix.mul_assoc]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [pairMatrix, tensorPullback4, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- An isometry `Bᵀ g B = g` of an invertible `g` preserves the inverse: `B g⁻¹ Bᵀ = g⁻¹`. -/
theorem mul_inv_mul_transpose_of_isometry {g B : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det)
    (hB : Bᵀ * g * B = g) : B * g⁻¹ * Bᵀ = g⁻¹ := by
  have h1 : (g⁻¹ * Bᵀ * g) * B = 1 := by
    calc (g⁻¹ * Bᵀ * g) * B = g⁻¹ * (Bᵀ * g * B) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB, Matrix.nonsing_inv_mul g hg]
  have h2 : B * (g⁻¹ * Bᵀ * g) = 1 := mul_eq_one_comm.mp h1
  calc B * g⁻¹ * Bᵀ = B * (g⁻¹ * Bᵀ * g) * g⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hg, Matrix.mul_one]
    _ = g⁻¹ := by rw [h2, Matrix.one_mul]

private theorem trace_conj_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Bk Gk : Matrix ι ι ℝ) (hK : Bk * Gk * Bkᵀ = Gk) (hKt : Bk * Gkᵀ * Bkᵀ = Gkᵀ) :
    Matrix.trace ((Bkᵀ * X * Bk)ᵀ * Gk * (Bkᵀ * X * Bk) * Gkᵀ) =
      Matrix.trace (Xᵀ * Gk * X * Gkᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e : Bkᵀ * (Xᵀ * Bk) * Gk * (Bkᵀ * X * Bk) * Gkᵀ =
      Bkᵀ * (Xᵀ * (Bk * Gk * Bkᵀ) * X * (Bk * Gkᵀ)) := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, hK]
  have e2 : Xᵀ * Gk * X * (Bk * Gkᵀ) * Bkᵀ = Xᵀ * Gk * X * (Bk * Gkᵀ * Bkᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [e2, hKt]

/-- **`T_abcd T^abcd` is a proper curvature invariant** of every invertible metric value `g`
(no symmetry of `g` or of `T` is needed, and `det B = 1` is not used). -/
theorem isProperCurvatureInvariant_kretschmannContraction {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : IsUnit g.det) : IsProperCurvatureInvariant g (kretschmannContraction g⁻¹) := by
  intro B hB _ T
  have hG : B * g⁻¹ * Bᵀ = g⁻¹ := mul_inv_mul_transpose_of_isometry hg hB
  have hGt : B * g⁻¹ᵀ * Bᵀ = g⁻¹ᵀ := by
    have h := congrArg Matrix.transpose hG
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at h
  have hK : (B ⊗ₖ B) * (g⁻¹ ⊗ₖ g⁻¹) * (B ⊗ₖ B)ᵀ = g⁻¹ ⊗ₖ g⁻¹ := by
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hG]
  have hKt : (B ⊗ₖ B) * (g⁻¹ ⊗ₖ g⁻¹)ᵀ * (B ⊗ₖ B)ᵀ = (g⁻¹ ⊗ₖ g⁻¹)ᵀ := by
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hGt]
  unfold kretschmannContraction
  rw [pairMatrix_tensorPullback4]
  exact trace_conj_invariant _ _ _ hK hKt

/-- `kretschmannContraction G` is continuous (a polynomial in the components). -/
theorem continuous_kretschmannContraction (G : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (kretschmannContraction G) := by
  have hP : Continuous (pairMatrix : (Fin n → Fin n → Fin n → Fin n → ℝ) → _) :=
    continuous_pi fun P => continuous_pi fun Q =>
      (continuous_apply Q.2).comp ((continuous_apply Q.1).comp
        ((continuous_apply P.2).comp (continuous_apply P.1)))
  unfold kretschmannContraction
  exact (((hP.matrix_transpose.matrix_mul continuous_const).matrix_mul hP).matrix_mul
    continuous_const).matrix_trace

theorem kretschmannContraction_zero (G : Matrix (Fin n) (Fin n) ℝ) :
    kretschmannContraction G 0 = 0 := by
  have h : pairMatrix (0 : Fin n → Fin n → Fin n → Fin n → ℝ) = 0 := by
    ext P Q
    rfl
  simp [kretschmannContraction, h]

/-! ## Closed form of the covariant Riemann tensor of a pp-wave -/

section PPWave

variable {H : ℝ → ℝ → ℝ → ℝ}

/-- Transverse Hessian `∂_i ∂_j H` of the profile at `p`. -/
noncomputable def ppWaveHess (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  partialDeriv i (partialDeriv j (ppWaveProfile H)) p

/-- Closed form of `R_{ασμν}` for `ppWave H`: the only nonzero components are
`R_{0i0j} = R_{i0j0} = −½ ∂_i∂_j H` and `R_{0ij0} = R_{i00j} = ½ ∂_i∂_j H`, `i, j ∈ {2, 3}`. -/
theorem ppWave_riemannLower (hH : ContDiff ℝ 2 (ppWaveProfile H)) (α σ μ ν : Fin 4)
    (p : Fin 4 → ℝ) :
    (ppWave H).riemannLower α σ μ ν p =
      if α = 0 ∧ (σ = 2 ∨ σ = 3) ∧ μ = 0 ∧ (ν = 2 ∨ ν = 3) then
        -(1 / 2 : ℝ) * ppWaveHess H p σ ν
      else if α = 0 ∧ (σ = 2 ∨ σ = 3) ∧ (μ = 2 ∨ μ = 3) ∧ ν = 0 then
        (1 / 2 : ℝ) * ppWaveHess H p σ μ
      else if (α = 2 ∨ α = 3) ∧ σ = 0 ∧ (μ = 2 ∨ μ = 3) ∧ ν = 0 then
        -(1 / 2 : ℝ) * ppWaveHess H p α μ
      else if (α = 2 ∨ α = 3) ∧ σ = 0 ∧ μ = 0 ∧ (ν = 2 ∨ ν = 3) then
        (1 / 2 : ℝ) * ppWaveHess H p α ν
      else 0 := by
  unfold MetricField.riemannLower ppWaveHess
  rw [Fin.sum_univ_four]
  simp only [ppWave_val, ppWaveMatrix, Matrix.of_apply]
  fin_cases α <;> fin_cases σ <;> simp [ppWave_riemann hH]

/-- Every component of `R_{abcd}` with an index equal to `1` (the `v` direction) vanishes. -/
theorem ppWave_riemannLower_eq_zero_of_one (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (α σ μ ν : Fin 4) (p : Fin 4 → ℝ) (h : α = 1 ∨ σ = 1 ∨ μ = 1 ∨ ν = 1) :
    (ppWave H).riemannLower α σ μ ν p = 0 := by
  rw [ppWave_riemannLower hH]
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-! ## The null boost -/

/-- The null boost at a point where the profile has value `h`:
`e_u ↦ s e_u + h(1 − s²)/(2s) e_v`, `e_v ↦ s⁻¹ e_v`, `e_x ↦ e_x`, `e_y ↦ e_y`
(columns are images of basis vectors). -/
noncomputable def ppWaveBoost (h s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s, 0, 0, 0;
     h * (1 - s ^ 2) / (2 * s), s⁻¹, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- The null boost is an isometry of the Brinkmann metric at `p`. -/
theorem ppWave_boost_isometry (p : Fin 4 → ℝ) {s : ℝ} (hs : s ≠ 0) :
    (ppWaveBoost (ppWaveProfile H p) s)ᵀ * (ppWave H).val p * ppWaveBoost (ppWaveProfile H p) s =
      (ppWave H).val p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ppWaveBoost, ppWave_val, ppWaveMatrix] <;>
    first | (field_simp; ring) | field_simp

/-- The null boost has determinant one. -/
theorem ppWave_boost_det (h : ℝ) {s : ℝ} (hs : s ≠ 0) : (ppWaveBoost h s).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, ppWaveBoost, hs]

/-- Weight of a basis direction under the boost, as seen by tensors vanishing on `e_v`. -/
private noncomputable def boostWeight (s : ℝ) (a : Fin 4) : ℝ :=
  if a = 0 then s else if a = 1 then 0 else 1

private theorem boost_col (h : ℝ) {s : ℝ} (T : Fin 4 → ℝ) (hT : T 1 = 0) (a : Fin 4) :
    ∑ i, ppWaveBoost h s i a * T i = boostWeight s a * T a := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> simp [ppWaveBoost, boostWeight, hT]

/-- **The boost rescales the curvature tensor:** `B_s^* R = s² R` at every point. -/
theorem ppWave_boost_pullback_riemann (hH : ContDiff ℝ 2 (ppWaveProfile H)) (p : Fin 4 → ℝ)
    (s : ℝ) :
    tensorPullback4 (ppWaveBoost (ppWaveProfile H p) s)
        (fun a b c d => (ppWave H).riemannLower a b c d p) =
      s ^ 2 • (fun a b c d => (ppWave H).riemannLower a b c d p) := by
  set B := ppWaveBoost (ppWaveProfile H p) s
  set R := fun a b c d => (ppWave H).riemannLower a b c d p with hRdef
  have hR1 : ∀ a b c d : Fin 4, a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 → R a b c d = 0 :=
    fun a b c d h => ppWave_riemannLower_eq_zero_of_one hH a b c d p h
  funext a b c d
  have hnest : tensorPullback4 B R a b c d =
      ∑ i, B i a * ∑ j, B j b * ∑ k, B k c * ∑ l, B l d * R i j k l := by
    unfold tensorPullback4
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hnest]
  have hl : ∀ i j k, ∑ l, B l d * R i j k l = boostWeight s d * R i j k d := fun i j k =>
    boost_col _ (fun l => R i j k l) (hR1 i j k 1 (Or.inr (Or.inr (Or.inr rfl)))) d
  simp_rw [hl]
  have hk : ∀ i j, ∑ k, B k c * (boostWeight s d * R i j k d) =
      boostWeight s c * (boostWeight s d * R i j c d) := fun i j =>
    boost_col _ (fun k => boostWeight s d * R i j k d)
      (by simp [hR1 i j 1 d (Or.inr (Or.inr (Or.inl rfl)))]) c
  simp_rw [hk]
  have hj : ∀ i, ∑ j, B j b * (boostWeight s c * (boostWeight s d * R i j c d)) =
      boostWeight s b * (boostWeight s c * (boostWeight s d * R i b c d)) := fun i =>
    boost_col _ (fun j => boostWeight s c * (boostWeight s d * R i j c d))
      (by simp [hR1 i 1 c d (Or.inr (Or.inl rfl))]) b
  simp_rw [hj]
  rw [boost_col _ (fun i => boostWeight s b * (boostWeight s c * (boostWeight s d * R i b c d)))
    (by simp [hR1 1 b c d (Or.inl rfl)]) a]
  simp only [Pi.smul_apply, smul_eq_mul, hRdef]
  rw [ppWave_riemannLower hH]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [boostWeight] <;> ring

/-- **Every continuous proper curvature invariant is blind to pp-waves.** For every `C²`
profile `H` (vacuum or not, flat or not) and every point `p`, any proper curvature invariant of the
metric value `g_p` that is continuous at `0` takes the same value on the curvature tensor `R_p`
as on the zero tensor. -/
theorem ppWave_curvatureInvariant_eq_zero_tensor (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) {I : (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ}
    (hI : IsProperCurvatureInvariant ((ppWave H).val p) I) (hc : ContinuousAt I 0) :
    I (fun a b c d => (ppWave H).riemannLower a b c d p) = I 0 := by
  refine curvatureInvariant_eq_of_scaling hI hc fun s hs => ?_
  refine ⟨ppWaveBoost (ppWaveProfile H p) (Real.sqrt s), ppWave_boost_isometry p ?_,
    ppWave_boost_det _ ?_, ?_⟩
  · exact (Real.sqrt_pos.mpr hs).ne'
  · exact (Real.sqrt_pos.mpr hs).ne'
  · rw [ppWave_boost_pullback_riemann hH p, Real.sq_sqrt hs.le]

/-- **Instance:** the Kretschmann-type contraction `R_abcd R^abcd` (indices raised with the
inverse of the metric value) of every `C²` pp-wave vanishes at every point. -/
theorem ppWave_kretschmannContraction_eq_zero (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) :
    kretschmannContraction ((ppWave H).val p)⁻¹
        (fun a b c d => (ppWave H).riemannLower a b c d p) = 0 := by
  have hdet : IsUnit ((ppWave H).val p).det :=
    isUnit_iff_ne_zero.mpr ((ppWave H).det_ne_zero p (Set.mem_univ p))
  rw [ppWave_curvatureInvariant_eq_zero_tensor hH p
    (isProperCurvatureInvariant_kretschmannContraction hdet)
    (continuous_kretschmannContraction _).continuousAt, kretschmannContraction_zero]

/-! ## The tidal tensor -/

/-- The unit timelike observer `u = ∂_u − ½(1 + H) ∂_v` at `p`. -/
noncomputable def ppWaveObserver (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, -(1 + ppWaveProfile H p) / 2, 0, 0]

/-- The observer is unit timelike: `g(u, u) = −1`. -/
theorem ppWaveObserver_norm (p : Fin 4 → ℝ) :
    ∑ a, ∑ b, (ppWave H).val p a b * ppWaveObserver H p a * ppWaveObserver H p b = -1 := by
  simp [Fin.sum_univ_four, ppWave_val, ppWaveMatrix, ppWaveObserver]
  ring

/-- The tidal (geodesic-deviation; electric Weyl in vacuum) tensor `E_ij = R_{i a j b} u^a u^b` seen by
the observer `u`. Geodesic deviation along `u` reads `D²ξ^i/dτ² = −E^i_j ξ^j`. -/
noncomputable def ppWaveTidal (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ b, (ppWave H).riemannLower i a j b p * ppWaveObserver H p a * ppWaveObserver H p b

/-- The tidal tensor of a pp-wave is minus one half of the transverse Hessian of the profile. -/
theorem ppWave_tidal (hH : ContDiff ℝ 2 (ppWaveProfile H)) (p : Fin 4 → ℝ) {i j : Fin 4}
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    ppWaveTidal H p i j = -(1 / 2 : ℝ) * ppWaveHess H p i j := by
  unfold ppWaveTidal
  simp only [Fin.sum_univ_four, ppWave_riemannLower hH, ppWaveObserver]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp

/-- The tidal tensor is purely transverse: `E_ij = 0` whenever `i` or `j` is `u` or `v`
(`R_{1abc} = 0`, and `R_{0a0b}u^a u^b` only sees the transverse `a, b`, where `u` vanishes). So the
`{2, 3}` block of `ppWave_tidal` is the whole tensor. -/
theorem ppWave_tidal_eq_zero_of_not_transverse (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) {i j : Fin 4} (h : i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1) :
    ppWaveTidal H p i j = 0 := by
  unfold ppWaveTidal
  simp only [Fin.sum_univ_four, ppWave_riemannLower hH, ppWaveObserver]
  rcases h with rfl | rfl | rfl | rfl <;> (try fin_cases i) <;> (try fin_cases j) <;> simp

/-- For the plus-polarised plane wave, `E_xx = −A(u)`. -/
theorem planeWave_tidal_22 {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ) :
    ppWaveTidal (planeWaveProfile A) p 2 2 = -A (p 0) := by
  rw [ppWave_tidal (planeWaveProfile_contDiff hA) p (Or.inl rfl) (Or.inl rfl)]
  have h := planeWave_riemann_1202 hA p
  rw [planeWave, ppWave_riemann (planeWaveProfile_contDiff hA)] at h
  simp only [true_or, and_self, ↓reduceIte] at h
  unfold ppWaveHess
  linarith

/-- **J-03.** For the plus-polarised vacuum plane wave with `A(u) ≠ 0` at `p`: every proper
curvature invariant continuous at `0` (in particular `R_abcd R^abcd`, see
`ppWave_kretschmannContraction_eq_zero`; for `P` and the other polynomial invariants of `R_{abcd}`
the inclusion is standard tensor algebra, not formalised here) takes its flat value at `p`, the
metric is vacuum, and yet the tidal tensor of the
unit observer is nonzero (`E_xx = −A(u) ≠ 0`), so freely falling test masses are accelerated
relative to each other. -/
theorem planeWave_invariants_blind_tidal_not {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {p : Fin 4 → ℝ} (hAp : A (p 0) ≠ 0) :
    (∀ I : (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ,
        IsProperCurvatureInvariant ((planeWave A).val p) I → ContinuousAt I 0 →
          I (fun a b c d => (planeWave A).riemannLower a b c d p) = I 0) ∧
      (∀ μ ν, (planeWave A).ricci μ ν p = 0) ∧
      ppWaveTidal (planeWaveProfile A) p 2 2 ≠ 0 := by
  refine ⟨fun I hI hc => ppWave_curvatureInvariant_eq_zero_tensor
    (planeWaveProfile_contDiff hA) p hI hc, fun μ ν => planeWave_ricci_zero hA μ ν p, ?_⟩
  rw [planeWave_tidal_22 hA p]
  exact neg_ne_zero.mpr hAp

end PPWave

end PseudoRiemannian
