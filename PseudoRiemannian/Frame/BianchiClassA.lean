import PseudoRiemannian.Frame.BianchiClassA.Connection
import PseudoRiemannian.Frame.BianchiClassA.Curvature

/-!
# General Bianchi Class A 4D Orthonormal Coframes via Cartan's Structure Equations

This file develops the general Cartan moving-frame computation for 4-dimensional Lorentzian
Bianchi Class A cosmological spacetimes
`ds² = -dt² + a₁(t)² (σ¹)² + a₂(t)² (σ²)² + a₃(t)² (σ³)²`,
where `(σ¹, σ², σ³)` is a `C^2` invertible spatial 3-coframe on an open set `U ⊆ (Fin 3 → ℝ)`
satisfying the constant-coefficient Bianchi Class A Maurer–Cartan equations
`dσⁱ = nᵢ σʲ ∧ σᵏ` for cyclic `(i, j, k)`.

## Contents
* `BianchiClassASpatial`: data of a `C^2` spatial 3-coframe with Bianchi Class A structure
  constants `(n₁, n₂, n₃)`.
* `bianchiClassAMetric` and `bianchiClassACoframe`: the induced 4D Lorentzian `MetricField 4`
  and `OrthonormalCoframe 3 g (-1)`.
* Explicit spin connection `bianchiClassASpinConn`, proved metric-compatible and torsion-free,
  and identified with `OrthonormalCoframe.connForm` via `OrthonormalCoframe.connForm_unique`.
* Exact 4D curvature formulas via `OrthonormalCoframe.curvForm_eq_riemann`:
  - 3D spatial Ricci scalar `bianchiClassA_spatialRicciScalar`,
  - 4D Ricci `00` component `bianchiClassA_ricci_00`,
  - 4D Ricci scalar curvature `bianchiClassA_scalarCurvature`,
  - 4D Einstein `00` component (Hamiltonian constraint) `bianchiClassA_einstein_00`,
  - Volume-curvature identity `bianchiClassA_volume_ricci_identity`.
-/
