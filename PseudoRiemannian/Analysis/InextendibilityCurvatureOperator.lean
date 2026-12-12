import PseudoRiemannian.Analysis.Inextendibility
import PseudoRiemannian.Frame.Equivalence

/-!
# Curvature-operator trace invariants and the endpoint lemma

For a chart metric `g` we view the covariant Riemann tensor as a matrix on ordered index pairs
and raise its first pair:

  `O(x)[(α, β), (μ, ν)] = ∑ p q, g^{αp} g^{βq} R_{pqμν}`.

The scalars `tr (O^k)` are parity-even curvature invariants. For `k = 2` this is
`R^{ab}{}_{cd} R^{cd}{}_{ab}` (equal to the Kretschmann scalar `R_{abcd}R^{abcd}` by pair symmetry;
the identification with the library's `kretschmann` is proved here only for Kerr); for `k = 3` it is the cubic
contraction `R^{ab}{}_{cd} R^{cd}{}_{ef} R^{ef}{}_{ab}`. No volume form enters, so no orientation
is needed.

Main results:

* `trace_pow_mul_mul_of_mul_eq_one`: `tr ((A T B)^k) = tr (T^k)` whenever `B A = 1`.
* `ChartTransition.curvatureOperator_eq`: across a `ChartTransition`, `O₁ = (J⁻¹ ⊗ J⁻¹) O₂ (J ⊗ J)`.
* `ChartTransition.riemannTracePow_eq`: `tr (O^k)` is chart-transition invariant.
* `MetricField.continuousOn_riemannTracePow`: continuity for `C²` metrics.
* `riemannTracePowInvariant`: the `ScalarInvariant` instance, usable with the endpoint lemma.
* `OrthonormalCoframe.riemannTracePow_eq_frame`: evaluation in an orthonormal frame, for a
  certified expansion of the curvature forms.
* `ScalarInvariant.isEmpty_extension_of_tendsto_abs_add_abs`: if `|I₁| + |I₂| → ∞` along the
  curve, there is no `C²` endpoint extension.
* `C2ClusterExtension`: the weaker data in which the curve only *accumulates* (frequently, inside
  the overlap) at an interior point of the extension; `ScalarInvariant.isEmpty_clusterExtension_of_tendsto_abs_add_abs`
  excludes it under the same hypothesis (a stronger emptiness statement).
-/

namespace PseudoRiemannian

open scoped Matrix Topology Kronecker
open Filter

/-- Traces of powers are invariant under `T ↦ A T B` when `B A = 1`. -/
theorem trace_pow_mul_mul_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A T B : Matrix ι ι ℝ) (hBA : B * A = 1) (k : ℕ) :
    ((A * T * B) ^ k).trace = (T ^ k).trace := by
  have hpow : ∀ m : ℕ, (A * T * B) ^ (m + 1) = A * T ^ (m + 1) * B := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ T (m + 1)]
      calc A * T ^ (m + 1) * B * (A * T * B)
          = A * T ^ (m + 1) * (B * A) * T * B := by simp only [Matrix.mul_assoc]
        _ = A * (T ^ (m + 1) * T) * B := by
          rw [hBA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  cases k with
  | zero => simp
  | succ m =>
    rw [hpow m, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hBA, Matrix.mul_one]

/-- Conjugation of the pair operator `(G ⊗ G) R` under `G ↦ P G Pᵀ`, `R ↦ (Qᵀ ⊗ Qᵀ) R (Q ⊗ Q)`
when `Q P = 1`. -/
theorem kronecker_pairOp_conj {m : Type*} [Fintype m] [DecidableEq m]
    (P Q G : Matrix m m ℝ) (R : Matrix (m × m) (m × m) ℝ) (hQP : Q * P = 1) :
    ((P * G * Pᵀ) ⊗ₖ (P * G * Pᵀ)) * ((Qᵀ ⊗ₖ Qᵀ) * R * (Q ⊗ₖ Q)) =
      (P ⊗ₖ P) * ((G ⊗ₖ G) * R) * (Q ⊗ₖ Q) := by
  have hkey : (Pᵀ ⊗ₖ Pᵀ) * (Qᵀ ⊗ₖ Qᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hQP, Matrix.transpose_one,
      Matrix.one_kronecker_one]
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (Pᵀ ⊗ₖ Pᵀ), hkey, Matrix.one_mul]

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The covariant Riemann tensor as a matrix on index pairs: `[(p, q), (μ, ν)] ↦ R_{pqμν}`. -/
noncomputable def riemannPairMatrix (x : Fin n → ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun i j => g.riemannLower i.1 i.2 j.1 j.2 x

/-- The curvature operator on index pairs, `O^{αβ}{}_{μν} = g^{αp} g^{βq} R_{pqμν}`. -/
noncomputable def curvatureOperator (x : Fin n → ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (g.inv x ⊗ₖ g.inv x) * g.riemannPairMatrix x

/-- The parity-even curvature invariant `tr (O^k)`. For `k = 3` this is
`R^{ab}{}_{cd} R^{cd}{}_{ef} R^{ef}{}_{ab}`. -/
noncomputable def riemannTracePow (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (g.curvatureOperator x ^ k).trace

theorem curvatureOperator_apply (x : Fin n → ℝ) (i j : Fin n × Fin n) :
    g.curvatureOperator x i j =
      ∑ p : Fin n, ∑ q : Fin n, g.inv x i.1 p * g.inv x i.2 q * g.riemannLower p q j.1 j.2 x := by
  simp [curvatureOperator, riemannPairMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]

/-- For a `C²` metric the curvature operator is continuous on the domain. -/
theorem continuousOn_curvatureOperator (hg : g.IsSmooth 2) :
    ContinuousOn (fun x => g.curvatureOperator x) g.domain := by
  have hI := g.continuousOn_inv hg
  have hR := g.continuousOn_riemannLower hg
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  simp_rw [curvatureOperator_apply]
  exact continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
    ((hI i.1 p).mul (hI i.2 q)).mul (hR p q j.1 j.2)

/-- For a `C²` metric each `tr (O^k)` is continuous on the domain. -/
theorem continuousOn_riemannTracePow (hg : g.IsSmooth 2) (k : ℕ) :
    ContinuousOn (g.riemannTracePow k) g.domain :=
  ((continuous_pow k).matrix_trace).comp_continuousOn (g.continuousOn_curvatureOperator hg)

end MetricField

namespace ChartTransition

variable {n : ℕ} {g₁ g₂ : MetricField n}

/-- Across a `ChartTransition` the curvature operator transforms by conjugation:
`O₁(x) = (J⁻¹ ⊗ J⁻¹) O₂(Φ x) (J ⊗ J)`. -/
theorem curvatureOperator_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) :
    g₁.curvatureOperator x =
      ((jacobian τ.toFun x)⁻¹ ⊗ₖ (jacobian τ.toFun x)⁻¹) * g₂.curvatureOperator (τ.toFun x) *
        (jacobian τ.toFun x ⊗ₖ jacobian τ.toFun x) := by
  set J := jacobian τ.toFun x with hJdef
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr (τ.det_ne_zero x hx)
  have hinv : g₁.inv x = J⁻¹ * g₂.inv (τ.toFun x) * (J⁻¹)ᵀ := by
    ext μ ν
    rw [τ.inv_eq hx μ ν]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hR : g₁.riemannPairMatrix x =
      (Jᵀ ⊗ₖ Jᵀ) * g₂.riemannPairMatrix (τ.toFun x) * (J ⊗ₖ J) := by
    rw [Matrix.mul_assoc]
    ext ⟨μ, ν⟩ ⟨ρ, σ⟩
    simp only [MetricField.riemannPairMatrix, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [τ.riemannLower_eq hx hg₂ μ ν ρ σ]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
  unfold MetricField.curvatureOperator
  rw [hinv, hR]
  exact kronecker_pairOp_conj J⁻¹ J _ _ (Matrix.mul_nonsing_inv J hunit)

/-- Chart-transition invariance of `tr (O^k)`. -/
theorem riemannTracePow_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (k : ℕ) :
    g₁.riemannTracePow k x = g₂.riemannTracePow k (τ.toFun x) := by
  unfold MetricField.riemannTracePow
  rw [τ.curvatureOperator_eq hx hg₂]
  refine trace_pow_mul_mul_of_mul_eq_one _ _ _ ?_ k
  have hunit : IsUnit (jacobian τ.toFun x).det := isUnit_iff_ne_zero.mpr (τ.det_ne_zero x hx)
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.one_kronecker_one]

end ChartTransition

/-- `tr (O^k)` as a chart-transition-invariant scalar, continuous for `C²` metrics. -/
noncomputable def riemannTracePowInvariant (n k : ℕ) : ScalarInvariant n where
  eval g := g.riemannTracePow k
  transport τ _ hx hg₂ := τ.riemannTracePow_eq hx hg₂ k
  continuousOn hg := MetricField.continuousOn_riemannTracePow _ hg k

namespace OrthonormalCoframe

variable {n : ℕ} {g : MetricField (n + 1)} {s : ℝ} (e : OrthonormalCoframe n g s)

/-- The frame curvature operator `Ô[(a, b), (c, d)] = η_a η_b R_{abcd}` of a component table. -/
noncomputable def frameCurvatureOperator (s : ℝ)
    (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  Matrix.of fun i j => sigDiag n s i.1 * sigDiag n s i.2 * R i.1 i.2 j.1 j.2

/-- If the lowered curvature forms expand as `Ω_{abμν} = ∑ R_{abcd} e^c_μ e^d_ν`, the coordinate
curvature operator is conjugate to the frame one: `O = (E ⊗ E) Ô (e ⊗ e)`. -/
theorem curvatureOperator_eq_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hΩ : ∀ a b μ ν : Fin (n + 1),
      e.curvFormLower a b μ ν x =
        ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), R a b c d * e.coframe x c μ * e.coframe x d ν) :
    g.curvatureOperator x =
      (e.frame x ⊗ₖ e.frame x) * frameCurvatureOperator s R * (e.coframe x ⊗ₖ e.coframe x) := by
  have hR : g.riemannPairMatrix x =
      ((e.coframe x)ᵀ ⊗ₖ (e.coframe x)ᵀ) * Matrix.of (fun i j => R i.1 i.2 j.1 j.2) *
        (e.coframe x ⊗ₖ e.coframe x) := by
    rw [Matrix.mul_assoc]
    ext ⟨α, β⟩ ⟨μ, ν⟩
    simp only [MetricField.riemannPairMatrix, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [e.riemannLower_eq_sum_frameR hx he R hΩ α β μ ν]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hη : frameCurvatureOperator s R =
      (etaMatrix n s ⊗ₖ etaMatrix n s) * Matrix.of (fun i j => R i.1 i.2 j.1 j.2) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [frameCurvatureOperator, etaMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  unfold MetricField.curvatureOperator
  rw [e.inv_metric_matrix_eq hx, hR, hη]
  exact kronecker_pairOp_conj (e.frame x) (e.coframe x) _ _ (e.coframe_mul_frame hx)

/-- Frame evaluation of `tr (O^k)`. -/
theorem riemannTracePow_eq_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hΩ : ∀ a b μ ν : Fin (n + 1),
      e.curvFormLower a b μ ν x =
        ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), R a b c d * e.coframe x c μ * e.coframe x d ν)
    (k : ℕ) :
    g.riemannTracePow k x = (frameCurvatureOperator s R ^ k).trace := by
  unfold MetricField.riemannTracePow
  rw [e.curvatureOperator_eq_frame hx he R hΩ]
  refine trace_pow_mul_mul_of_mul_eq_one _ _ _ ?_ k
  rw [← Matrix.mul_kronecker_mul, e.coframe_mul_frame hx, Matrix.one_kronecker_one]

end OrthonormalCoframe

namespace ScalarInvariant

variable {n : ℕ}

/-- Two invariants together: if `|I₁| + |I₂| → ∞` along `γ`, then `γ` has no `C²` endpoint
extension. Neither invariant need diverge on its own. -/
theorem isEmpty_extension_of_tendsto_abs_add_abs (I₁ I₂ : ScalarInvariant n) {ι : Type*}
    {g : MetricField n} {γ : ι → Fin n → ℝ} {l : Filter ι} [l.NeBot]
    (h : Tendsto (fun s => |I₁.eval g (γ s)| + |I₂.eval g (γ s)|) l atTop) :
    IsEmpty (C2EndpointExtension g γ l) := by
  refine ⟨fun E => ?_⟩
  have h₁ := (I₁.tendsto_of_extension E).abs
  have h₂ := (I₂.tendsto_of_extension E).abs
  exact not_tendsto_atTop_of_tendsto_nhds (h₁.add h₂) h

end ScalarInvariant

/-! ### Cluster-point extensions

`C2EndpointExtension` asks the transported curve to *converge*. The obstruction only needs it to
*accumulate* at a point of the extension: frequently along `l` the curve lies in the overlap and
its image lies in any given neighbourhood of the point. (Only *frequent* membership in the
overlap is required, which is what accumulation at a point of a manifold extension provides.)
We record these weaker data and prove the stronger emptiness statement. -/

/-- A `C²` extension in which the curve accumulates at an interior point of the extension chart:
for every neighbourhood `U` of the point, frequently along `l` the curve lies in the overlap and
its image lies in `U`. The curve need neither converge nor stay in the overlap eventually. Every
`C2EndpointExtension` gives one (`C2EndpointExtension.toClusterExtension`, for `l ≠ ⊥`). -/
structure C2ClusterExtension {n : ℕ} {ι : Type*} (g : MetricField n) (γ : ι → Fin n → ℝ)
    (l : Filter ι) where
  /-- The chart metric of the extension near the cluster point. -/
  target : MetricField n
  /-- The extension metric is `C²` on its domain. -/
  target_smooth : target.IsSmooth 2
  /-- An isometric `C³` coordinate change from part of `g.domain` into the extension chart. -/
  chart : ChartTransition g target
  /-- The cluster point in the extension. -/
  point : Fin n → ℝ
  /-- The cluster point is an interior point of the extension chart. -/
  point_mem : point ∈ target.domain
  /-- The curve accumulates at the cluster point, inside the overlap. -/
  frequently_near : ∀ U ∈ 𝓝 point, ∃ᶠ s in l, γ s ∈ chart.overlap ∧ chart.toFun (γ s) ∈ U

/-- A convergent endpoint is in particular a cluster point. -/
def C2EndpointExtension.toClusterExtension {n : ℕ} {ι : Type*} {g : MetricField n}
    {γ : ι → Fin n → ℝ} {l : Filter ι} [l.NeBot] (E : C2EndpointExtension g γ l) :
    C2ClusterExtension g γ l where
  target := E.target
  target_smooth := E.target_smooth
  chart := E.chart
  point := E.endpoint
  point_mem := E.endpoint_mem
  frequently_near _ hU := (E.eventually_mem.and (E.tendsto_endpoint hU)).frequently

namespace ScalarInvariant

variable {n : ℕ}

/-- If `|I₁| + |I₂| → ∞` along `γ`, the transported curve cannot even accumulate at an interior
point of a `C²` extension. -/
theorem isEmpty_clusterExtension_of_tendsto_abs_add_abs (I₁ I₂ : ScalarInvariant n) {ι : Type*}
    {g : MetricField n} {γ : ι → Fin n → ℝ} {l : Filter ι}
    (h : Tendsto (fun s => |I₁.eval g (γ s)| + |I₂.eval g (γ s)|) l atTop) :
    IsEmpty (C2ClusterExtension g γ l) := by
  refine ⟨fun E => ?_⟩
  have hU : E.target.domain ∈ 𝓝 E.point := E.target.isOpen_domain.mem_nhds E.point_mem
  have hc₁ : ContinuousAt (I₁.eval E.target) E.point := (I₁.continuousOn E.target_smooth).continuousAt hU
  have hc₂ : ContinuousAt (I₂.eval E.target) E.point := (I₂.continuousOn E.target_smooth).continuousAt hU
  set C := |I₁.eval E.target E.point| + |I₂.eval E.target E.point| + 1
  have hcont : ContinuousAt (fun y => |I₁.eval E.target y| + |I₂.eval E.target y|) E.point :=
    hc₁.abs.add hc₂.abs
  have hnear : {y | |I₁.eval E.target y| + |I₂.eval E.target y| < C} ∈ 𝓝 E.point :=
    hcont.eventually (gt_mem_nhds (by simp [C]))
  obtain ⟨s, ⟨hmem, hs⟩, hbig⟩ :=
    ((E.frequently_near _ hnear).and_eventually (tendsto_atTop.1 h C)).exists
  have hs' : |I₁.eval E.target (E.chart.toFun (γ s))| + |I₂.eval E.target (E.chart.toFun (γ s))| < C := hs
  rw [I₁.transport E.chart hmem E.target_smooth, I₂.transport E.chart hmem E.target_smooth] at hbig
  linarith

/-- Single-invariant version: `|I| → ∞` along `γ` excludes every `C2ClusterExtension`. -/
theorem isEmpty_clusterExtension_of_tendsto_abs_atTop (I : ScalarInvariant n) {ι : Type*}
    {g : MetricField n} {γ : ι → Fin n → ℝ} {l : Filter ι}
    (h : Tendsto (fun s => |I.eval g (γ s)|) l atTop) :
    IsEmpty (C2ClusterExtension g γ l) :=
  isEmpty_clusterExtension_of_tendsto_abs_add_abs I I
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (abs_nonneg _)) h)

end ScalarInvariant

end PseudoRiemannian
