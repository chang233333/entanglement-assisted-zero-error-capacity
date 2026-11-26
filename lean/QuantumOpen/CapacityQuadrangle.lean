import QuantumOpen.CapacityTraceBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace QuantumOpen.CapacityQuadrangle

open CapacityTraceBound

abbrev Vertex := Fin 112

private def digit (n i : ℕ) : ℕ := n / 3 ^ i % 3

private def isotropic (n : ℕ) : Bool :=
  let a := digit n 0
  let b := digit n 1
  let c := digit n 2
  let d := digit n 3
  let e := digit n 4
  let f := digit n 5
  (a * b + c * d + e * e + f * f) % 3 == 0

private def canonical (n : ℕ) : Bool :=
  ((List.range 6).map (digit n)).find? (· != 0) == some 1

private def vertexCodes : Array ℕ :=
  ((List.range (3 ^ 6)).filter fun n => canonical n && isotropic n).toArray

theorem vertexCodes_size : vertexCodes.size = 112 := by native_decide

private def vertexCode (i : Vertex) : ℕ := vertexCodes[i.val]'(by
  rw [vertexCodes_size]
  exact i.isLt)

private def polar (x y : ℕ) : ℕ :=
  (digit x 0 * digit y 1 + digit x 1 * digit y 0 +
    digit x 2 * digit y 3 + digit x 3 * digit y 2 +
    2 * digit x 4 * digit y 4 + 2 * digit x 5 * digit y 5) % 3

/-- Adjacency in the point graph of the elliptic quadric `Q⁻(5,3)`. -/
def adj (i j : Vertex) : Bool := i != j && polar (vertexCode i) (vertexCode j) == 0

/-- The reflexive confusability relation of the 112-vertex graph. -/
def conf (i j : Vertex) : Prop := i = j ∨ adj i j = true

private def adjacencyInt : Matrix Vertex Vertex ℤ := fun i j => if adj i j then 1 else 0

private def onesInt : Matrix Vertex Vertex ℤ := fun _ _ => 1

theorem adj_symm : ∀ i j, adj i j = adj j i := by native_decide

theorem adj_loopless (i : Vertex) : adj i i = false := by simp [adj]

private theorem adjacencyInt_degree : ∀ i, ∑ j, adjacencyInt i j = 30 := by native_decide

private theorem adjacencyInt_square_entries : ∀ i j,
    (adjacencyInt * adjacencyInt) i j =
      ((20 : ℤ) • (1 : Matrix Vertex Vertex ℤ) - (8 : ℤ) • adjacencyInt + (10 : ℤ) • onesInt) i j := by
  native_decide

abbrev Mat := Matrix Vertex Vertex ℂ

noncomputable def A : Mat := adjacencyInt.map (Int.castRingHom ℂ)

def J : Mat := fun _ _ => 1

theorem A_selfadjoint : Aᴴ = A := by
  ext i j
  simp [A, adjacencyInt, conjTranspose_apply, adj_symm j i]

theorem A_diagonal (v : Vertex) : A v v = 0 := by simp [A, adjacencyInt, adj_loopless]

theorem A_zero {v w : Vertex} (h : adj v w = false) : A v w = 0 := by
  simp [A, adjacencyInt, h]

theorem A_degree (v : Vertex) : ∑ w, A v w = 30 := by
  change ∑ w, Int.castRingHom ℂ (adjacencyInt v w) = 30
  rw [← map_sum, adjacencyInt_degree v]
  norm_num

theorem A_square : A * A = (20 : ℂ) • (1 : Mat) - (8 : ℂ) • A + (10 : ℂ) • J := by
  ext i j
  have h := congrArg (fun z : ℤ => (z : ℂ)) (adjacencyInt_square_entries i j)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at h
  simpa [A, J, onesInt, Matrix.mul_apply, Matrix.one_apply, zsmul_eq_mul] using h

private theorem J_selfadjoint : Jᴴ = J := by
  ext i j
  simp [J, conjTranspose_apply]

private theorem J_square : J * J = (112 : ℂ) • J := by
  ext i j
  norm_num [J, Matrix.mul_apply, Finset.sum_const, Fintype.card_fin]

private theorem A_mul_J : A * J = (30 : ℂ) • J := by
  ext i j
  simp [J, Matrix.mul_apply, A_degree]

private noncomputable def P0 : Mat := (1 / 112 : ℂ) • J

private noncomputable def Pminus : Mat :=
  (1 / 12 : ℂ) • ((2 : ℂ) • (1 : Mat) - A + (28 : ℂ) • P0)

private theorem P0_selfadjoint : P0ᴴ = P0 := by
  simp [P0, conjTranspose_smul, J_selfadjoint]

private theorem Pminus_selfadjoint : Pminusᴴ = Pminus := by
  simp [Pminus, conjTranspose_smul, A_selfadjoint, P0_selfadjoint]

private theorem J_eq : J = (112 : ℂ) • P0 := by
  rw [P0]
  module

private theorem P0_square : P0 * P0 = P0 := by
  simp only [P0, Matrix.smul_mul, Matrix.mul_smul, J_square]
  module

private theorem A_mul_P0 : A * P0 = (30 : ℂ) • P0 := by
  simp only [P0, Matrix.mul_smul, A_mul_J]
  module

private theorem P0_mul_A : P0 * A = (30 : ℂ) • P0 := by
  have h := congrArg Matrix.conjTranspose A_mul_P0
  simpa [conjTranspose_mul, conjTranspose_smul, A_selfadjoint, P0_selfadjoint] using h

private theorem Pminus_mul_P0 : Pminus * P0 = 0 := by
  simp only [Pminus, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, A_mul_P0, P0_square, one_mul]
  module

private theorem P0_mul_Pminus : P0 * Pminus = 0 := by
  have h := congrArg Matrix.conjTranspose Pminus_mul_P0
  simpa [conjTranspose_mul, P0_selfadjoint, Pminus_selfadjoint] using h

private theorem Pminus_square : Pminus * Pminus = Pminus := by
  simp only [Pminus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, A_mul_P0, P0_mul_A, P0_square, A_square,
    one_mul, mul_one, J_eq]
  module

private theorem P0_diagonal (v : Vertex) : P0 v v = (1 / 112 : ℂ) := by simp [P0, J]

private theorem Pminus_diagonal (v : Vertex) : Pminus v v = (3 / 16 : ℂ) := by
  norm_num [Pminus, A_diagonal, P0_diagonal, Matrix.one_apply]

private theorem P0_trace : P0.trace = 1 := by
  norm_num [Matrix.trace, P0_diagonal, Finset.sum_const, Fintype.card_fin]

private theorem Pminus_trace : Pminus.trace = 21 := by
  norm_num [Matrix.trace, Pminus_diagonal, Finset.sum_const, Fintype.card_fin]

private theorem P0_pos : P0.PosSemidef := by
  simpa [P0_selfadjoint, P0_square] using posSemidef_conjTranspose_mul_self P0

private theorem Pminus_pos : Pminus.PosSemidef := by
  simpa [Pminus_selfadjoint, Pminus_square] using posSemidef_conjTranspose_mul_self Pminus

private noncomputable def combo (a b : ℝ) : Mat := a • Pminus + b • P0

private theorem combo_selfadjoint (a b : ℝ) : (combo a b)ᴴ = combo a b := by
  simp [combo, conjTranspose_smul, P0_selfadjoint, Pminus_selfadjoint]

private theorem combo_mul (a b c d : ℝ) : combo a b * combo c d = combo (a * c) (b * d) := by
  simp [combo, Matrix.add_mul, Matrix.mul_add, Pminus_square, P0_square,
    Pminus_mul_P0, P0_mul_Pminus, smul_smul, mul_comm c a, mul_comm d b]

private theorem combo_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (combo a b).PosSemidef :=
  (Pminus_pos.smul ha).add (P0_pos.smul hb)

private noncomputable def R : Mat := combo (Real.sqrt (6 / 5)) (Real.sqrt 2)

private noncomputable def Uplus : Mat := combo (Real.sqrt 5) (Real.sqrt 7)

private noncomputable def Uminus : Mat := combo (Real.sqrt 5) (-Real.sqrt 7)

private theorem R_selfadjoint : Rᴴ = R := combo_selfadjoint _ _

private theorem Uplus_selfadjoint : Uplusᴴ = Uplus := combo_selfadjoint _ _

private theorem Uminus_selfadjoint : Uminusᴴ = Uminus := combo_selfadjoint _ _

private theorem sqrt_product (a : ℝ) (ha : 0 ≤ a) : Real.sqrt a * Real.sqrt a = a :=
  Real.mul_self_sqrt ha

private theorem R_square : R * R = combo (6 / 5) 2 := by
  unfold R
  rw [combo_mul, sqrt_product _ (by norm_num), sqrt_product _ (by norm_num)]

private theorem Uplus_square : Uplus * Uplus = combo 5 7 := by
  unfold Uplus
  rw [combo_mul, sqrt_product _ (by norm_num), sqrt_product _ (by norm_num)]

private theorem Uminus_square : Uminus * Uminus = combo 5 7 := by
  unfold Uminus
  rw [combo_mul, neg_mul_neg, sqrt_product _ (by norm_num), sqrt_product _ (by norm_num)]

private theorem weighted_pairing : (R * Uminus)ᴴ * (R * Uplus) = (1 : Mat) - (1 / 2 : ℂ) • A := by
  rw [conjTranspose_mul, R_selfadjoint, Uminus_selfadjoint]
  have h : Uminus * R * (R * Uplus) = Uminus * (R * R) * Uplus := by noncomm_ring
  rw [h, R_square]
  unfold Uminus Uplus
  rw [combo_mul, combo_mul]
  have h₁ : Real.sqrt 5 * (6 / 5) * Real.sqrt 5 = 6 := by
    rw [mul_comm (Real.sqrt 5) (6 / 5), mul_assoc, sqrt_product _ (by norm_num)]
    norm_num
  have h₂ : -Real.sqrt 7 * 2 * Real.sqrt 7 = -14 := by
    rw [neg_mul, neg_mul, mul_comm (Real.sqrt 7) 2, mul_assoc, sqrt_product _ (by norm_num)]
    norm_num
  rw [h₁, h₂]
  simp only [combo, Pminus]
  module

private theorem column_pairing (X Y : Mat) (v w : Vertex) :
    star (fun i => Y i v) ⬝ᵥ (fun i => X i w) = (Yᴴ * X) v w := by
  rfl

private theorem unit_column {U : Mat} (hU : Uᴴ = U) (hsq : U * U = combo 5 7) (v : Vertex) :
    star (fun i => U i v) ⬝ᵥ (fun i => U i v) = 1 := by
  rw [column_pairing, hU, hsq]
  norm_num [combo, Pminus_diagonal, P0_diagonal, Complex.real_smul]

private theorem unit_outer_le (u : Vertex → ℂ) (h : star u ⬝ᵥ u = 1) :
    ((1 : Mat) - vecMulVec u (star u)).PosSemidef := by
  let P := vecMulVec u (star u)
  have hP : Pᴴ = P := (posSemidef_vecMulVec_self_star u).isHermitian.eq
  have hpp : P * P = P := by
    change vecMulVec u (star u) * vecMulVec u (star u) = vecMulVec u (star u)
    simp [vecMulVec_mul_vecMulVec, h]
  have hid : ((1 : Mat) - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hpp]
  change ((1 : Mat) - P).PosSemidef
  simpa [conjTranspose_sub, hP, hid] using posSemidef_conjTranspose_mul_self ((1 : Mat) - P)

private theorem weighted_outer_le (U : Mat) (hU : Uᴴ = U) (hsq : U * U = combo 5 7) (v : Vertex) :
    (combo (6 / 5) 2 - vecMulVec (fun i => (R * U) i v)
      (star (fun i => (R * U) i v))).PosSemidef := by
  let u : Vertex → ℂ := fun i => U i v
  have h := (unit_outer_le u (unit_column hU hsq v)).mul_mul_conjTranspose_same R
  have ident : R * vecMulVec u (star u) * Rᴴ = vecMulVec (R *ᵥ u) (star (R *ᵥ u)) := by
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  have hu : R *ᵥ u = fun i => (R * U) i v := by rfl
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, ident, hu, R_selfadjoint, R_square] at h
  exact h

/-- Exact rational-price certificate for the 112-vertex graph. -/
noncomputable def certificate : Certificate conf Vertex where
  x v i := (R * Uplus) i v
  y v i := (R * Uminus) i v
  Q := combo (6 / 5) 2
  positive := combo_pos (by norm_num) (by norm_num)
  pairing_self v := by
    rw [column_pairing, weighted_pairing]
    simp [A_diagonal]
  pairing_zero v w h := by
    have hvw : v ≠ w := fun he => h (Or.inl he)
    have ha : adj v w = false := Bool.eq_false_of_not_eq_true fun he => h (Or.inr he)
    rw [column_pairing, weighted_pairing]
    simp [hvw, A_zero ha]
  x_le := weighted_outer_le Uplus Uplus_selfadjoint Uplus_square
  y_le := weighted_outer_le Uminus Uminus_selfadjoint Uminus_square

theorem certificate_trace : certificate.Q.trace.re = (136 / 5 : ℝ) := by
  change (combo (6 / 5) 2).trace.re = _
  norm_num [combo, trace_add, trace_smul, Pminus_trace, P0_trace, Complex.real_smul]

/-- Uniform block-length bound for arbitrary finite-dimensional shared-state codes. -/
theorem block_message_bound {I W : Type*} [Fintype I] [Fintype W] [DecidableEq W]
    (n : ℕ) (ρ : Matrix W W ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (D : I → Word Vertex n → Matrix W W ℂ) (hD : ∀ i v, (D i v).PosSemidef)
    (hsum : ∀ i, ∑ v, D i v = ρ)
    (hconf : ∀ i j, i ≠ j → ∀ v w, wordConf conf n v w → D i v * D j w = 0) :
    (Fintype.card I : ℝ) ≤ (136 / 5 : ℝ) ^ n := by
  rw [← certificate_trace]
  exact certificate.block_message_bound n ρ hρ htrace D hD hsum hconf

theorem block_rate_bound {I W : Type*} [Fintype I] [Fintype W] [DecidableEq W]
    {n : ℕ} (hn : n ≠ 0) (ρ : Matrix W W ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (D : I → Word Vertex n → Matrix W W ℂ) (hD : ∀ i v, (D i v).PosSemidef)
    (hsum : ∀ i, ∑ v, D i v = ρ)
    (hconf : ∀ i j, i ≠ j → ∀ v w, wordConf conf n v w → D i v * D j w = 0) :
    (Fintype.card I : ℝ) ^ (n⁻¹ : ℝ) ≤ (136 / 5 : ℝ) := by
  have h := Real.rpow_le_rpow (Nat.cast_nonneg (Fintype.card I))
    (block_message_bound n ρ hρ htrace D hD hsum hconf) (inv_nonneg.mpr (Nat.cast_nonneg n))
  rwa [Real.pow_rpow_inv_natCast (by norm_num) hn] at h

theorem strict_gap : (136 / 5 : ℝ) < 28 := by norm_num

private theorem A_one {v w : Vertex} (h : adj v w = true) : A v w = 1 := by
  simp [A, adjacencyInt, h]

private theorem J_mul_P0 : J * P0 = J := by
  rw [J_eq, Matrix.smul_mul, P0_square]

private theorem J_mul_Pminus : J * Pminus = 0 := by
  rw [J_eq, Matrix.smul_mul, P0_mul_Pminus, smul_zero]

private theorem J_trace : J.trace = 112 := by
  norm_num [Matrix.trace, J, Finset.sum_const, Fintype.card_fin]

/-- Primal feasible set of the Lovász SDP for the confusability graph. -/
def ThetaFeasible (X : Mat) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ v w, adj v w = true → X v w = 0

private noncomputable def primal : Mat := (1 / 112 : ℝ) • combo 4 28

private theorem primal_formula : primal =
    (1 / 112 : ℂ) • ((1 : Mat) + (1 / 3 : ℂ) • (J - 1 - A)) := by
  simp only [primal, combo, Pminus, J_eq]
  module

private theorem primal_feasible : ThetaFeasible primal := by
  refine ⟨(combo_pos (by norm_num) (by norm_num)).smul (by norm_num), ?_, ?_⟩
  · norm_num [primal, combo, trace_add, trace_smul, Pminus_trace, P0_trace, Complex.real_smul]
  · intro v w hvw
    have hne : v ≠ w := by
      intro he
      subst w
      rw [adj_loopless] at hvw
      contradiction
    rw [primal_formula]
    simp [J, hne, A_one hvw]

private theorem primal_value : (J * primal).trace.re = 28 := by
  simp only [primal, combo, Matrix.mul_smul, Matrix.mul_add, J_mul_Pminus, J_mul_P0,
    smul_zero, zero_add, smul_smul, trace_smul, J_trace]
  norm_num [Complex.real_smul]

private noncomputable def Pplus : Mat := (1 : Mat) - P0 - Pminus

private theorem Pplus_positive : Pplus.PosSemidef := by
  have hself : Pplusᴴ = Pplus := by simp [Pplus, conjTranspose_sub, P0_selfadjoint, Pminus_selfadjoint]
  have hsquare : Pplus * Pplus = Pplus := by
    simp only [Pplus, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, P0_square,
      Pminus_square, P0_mul_Pminus, Pminus_mul_P0]
    abel
  simpa [hself, hsquare] using posSemidef_conjTranspose_mul_self Pplus

private theorem dual_positive : (((28 : ℂ) • (1 : Mat)) + (14 / 5 : ℂ) • A - J).PosSemidef := by
  have h : (28 : ℂ) • (1 : Mat) + (14 / 5 : ℂ) • A - J = (168 / 5 : ℝ) • Pplus := by
    simp only [Pplus, Pminus, J_eq]
    module
  rw [h]
  exact Pplus_positive.smul (by norm_num)

open scoped MatrixOrder in
private theorem trace_product_nonnegative {X Y : Mat} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (Y * X).trace.re := by
  have h := (hY.conjTranspose_mul_mul_same (CFC.sqrt X)).trace_nonneg
  rw [(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq, trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self X hX.nonneg, trace_mul_comm] at h
  exact (Complex.nonneg_iff.mp h).1

private theorem adjacency_trace_zero {X : Mat} (hX : ThetaFeasible X) : (A * X).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro w _
  cases h : adj v w
  · rw [A_zero h, zero_mul]
  · rw [hX.2.2 w v (adj_symm v w ▸ h), mul_zero]

private theorem dual_bound (X : Mat) (hX : ThetaFeasible X) : (J * X).trace.re ≤ 28 := by
  have h := trace_product_nonnegative hX.1 dual_positive
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, one_mul, trace_sub, trace_add,
    trace_smul, hX.2.1, adjacency_trace_zero hX, smul_eq_mul, mul_one, mul_zero, add_zero,
    Complex.sub_re] at h
  change 0 ≤ (28 : ℝ) - (J * X).trace.re at h
  exact sub_nonneg.mp h

/-- A feasible primal point attains 28, and the dual bounds every feasible point by 28. -/
theorem lovasz_sdp_optimum : (∃ X : Mat, ThetaFeasible X ∧ (J * X).trace.re = 28) ∧
    (∀ X : Mat, ThetaFeasible X → (J * X).trace.re ≤ 28) :=
  ⟨⟨primal, primal_feasible, primal_value⟩, dual_bound⟩

end QuantumOpen.CapacityQuadrangle
