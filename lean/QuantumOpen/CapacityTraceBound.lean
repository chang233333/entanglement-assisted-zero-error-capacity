import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace QuantumOpen.CapacityTraceBound

variable {U : Type*} [Fintype U]

/-- The Hermitian part of a complex matrix. -/
noncomputable def hermitianPart (T : Matrix U U ℂ) : Matrix U U ℂ :=
  (1 / 2 : ℝ) • (T + Tᴴ)

private theorem trace_hermitianPart (T : Matrix U U ℂ) :
    (hermitianPart T).trace.re = T.trace.re := by
  simp [hermitianPart, trace_add, trace_smul, trace_conjTranspose, Complex.add_re]
  ring

private theorem hermitianPart_compress (P T : Matrix U U ℂ) (hP : Pᴴ = P) :
    hermitianPart (P * T * P) = P * hermitianPart T * P := by
  simp [hermitianPart, conjTranspose_mul, hP, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, mul_assoc]

private theorem trace_compress_le (B T P : Matrix U U ℂ) (hP : Pᴴ = P)
    (h : (B - hermitianPart T).PosSemidef) :
    (P * T * P).trace.re ≤ (P * B * P).trace.re := by
  have hp := (h.conjTranspose_mul_mul_same P).trace_nonneg
  rw [hP, Matrix.mul_sub, Matrix.sub_mul, trace_sub, ← hermitianPart_compress P T hP] at hp
  have hreal := (Complex.nonneg_iff.mp hp).1
  rw [Complex.sub_re, trace_hermitianPart, sub_nonneg] at hreal
  exact hreal

/-- Projection onto the range, with the associated annihilation identity. -/
private theorem exists_range_projection [DecidableEq U] (A : Matrix U U ℂ) :
    ∃ P : Matrix U U ℂ, Pᴴ = P ∧ P * P = P ∧ P * A = A ∧
      ∀ B : Matrix U U ℂ, B * A = 0 → B * P = 0 := by
  let E := EuclideanSpace ℂ U
  let e : (E →ₗ[ℂ] E) ≃⋆ₐ[ℂ] Matrix U U ℂ :=
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun U ℂ)
  let a := e.symm A
  let S := LinearMap.range a
  let p := S.starProjection.toLinearMap
  refine ⟨e p, ?_, ?_, ?_, ?_⟩
  · change star (e p) = e p
    rw [← map_star]
    congr 1
    exact (LinearMap.isSymmetric_iff_isSelfAdjoint p).mp S.starProjection_isSymmetric
  · rw [← map_mul]
    congr 1
    apply LinearMap.ext
    intro x
    exact S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)
  · have hea : e a = A := e.apply_symm_apply A
    rw [← hea, ← map_mul]
    congr 1
    apply LinearMap.ext
    intro x
    exact S.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  · intro B hBA
    let b := e.symm B
    have heb : e b = B := e.apply_symm_apply B
    have hea : e a = A := e.apply_symm_apply A
    have hba : b * a = 0 := by
      apply e.injective
      change e (b * a) = e 0
      rw [map_mul e, hea, heb, hBA, map_zero]
    have hbp : b * p = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨z, hz⟩ := S.starProjection_apply_mem x
      have hz' : a z = p x := hz
      change b (p x) = 0
      rw [← hz']
      exact LinearMap.congr_fun hba z
    calc
      B * e p = e (b * p) := by rw [map_mul e, heb]
      _ = 0 := by rw [hbp, map_zero]

/-- A common Loewner upper bound for the Hermitian parts controls the total trace of
any pairwise annihilating family. No commutation with the common upper bound is required. -/
theorem trace_sum_le_of_mul_eq_zero [DecidableEq U] {I : Type*}
    (s : Finset I) (T : I → Matrix U U ℂ) (B : Matrix U U ℂ)
    (hB : B.PosSemidef)
    (hupper : ∀ i ∈ s, (B - hermitianPart (T i)).PosSemidef)
    (hzero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → T i * T j = 0) :
    (∑ i ∈ s, (T i).trace.re) ≤ B.trace.re := by
  classical
  induction s using Finset.induction_on generalizing T B with
  | empty => simpa using (Complex.nonneg_iff.mp hB.trace_nonneg).1
  | insert i s hi ih =>
    obtain ⟨P, hP, hPP, hPT, hkill⟩ := exists_range_projection (T i)
    let R : Matrix U U ℂ := 1 - P
    have hR : Rᴴ = R := by simp [R, hP]
    have hRR : R * R = R := by
      simp [R, Matrix.mul_sub, Matrix.sub_mul, hPP]
    have into (j : I) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hjR (j : I) (hj : j ∈ s) : T j * R = T j := by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp [R, Matrix.mul_sub, hkill (T j) (hzero j (into j hj) i (Finset.mem_insert_self i s) hji)]
    have htrace_i : (P * T i * P).trace = (T i).trace := by
      rw [hPT, trace_mul_comm, hPT]
    have htrace_j (j : I) (hj : j ∈ s) : (R * T j * R).trace = (T j).trace := by
      rw [mul_assoc, hjR j hj, trace_mul_comm, hjR j hj]
    have hle_i := trace_compress_le B (T i) P hP (hupper i (Finset.mem_insert_self i s))
    rw [htrace_i] at hle_i
    have hrest := ih (fun j => R * T j * R) (R * B * R)
      (by simpa only [hR] using hB.conjTranspose_mul_mul_same R)
      (fun j hj => by
        have := (hupper j (into j hj)).conjTranspose_mul_mul_same R
        simpa only [hR, hermitianPart_compress R (T j) hR, Matrix.mul_sub, Matrix.sub_mul] using this)
      (fun j hj k hk hjk => by
        change (R * T j * R) * (R * T k * R) = 0
        calc
          _ = R * ((T j * R) * R) * T k * R := by noncomm_ring
          _ = R * (T j * T k) * R := by rw [hjR j hj, hjR j hj, mul_assoc R (T j) (T k)]
          _ = 0 := by simp [hzero j (into j hj) k (into k hk) hjk])
    have hre : (∑ j ∈ s, (R * T j * R).trace.re) = ∑ j ∈ s, (T j).trace.re :=
      Finset.sum_congr rfl fun j hj => congrArg Complex.re (htrace_j j hj)
    rw [hre] at hrest
    have hsplit : (P * B * P).trace + (R * B * R).trace = B.trace := by
      rw [trace_mul_cycle P B P, trace_mul_cycle R B R, hPP, hRR, ← trace_add,
        ← Matrix.add_mul, show P + R = 1 by simp [R], one_mul]
    rw [Finset.sum_insert hi]
    simpa only [← Complex.add_re, hsplit] using add_le_add hle_i hrest

open scoped MatrixOrder in
theorem posSemidef_kronecker {W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    {A : Matrix U U ℂ} {B : Matrix W W ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  have hX : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hY : (CFC.sqrt B)ᴴ * CFC.sqrt B = B := by
    rw [(CFC.sqrt_nonneg B).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  simpa only [conjTranspose_kronecker, ← mul_kronecker_mul, hX, hY] using
    posSemidef_conjTranspose_mul_self (CFC.sqrt A ⊗ₖ CFC.sqrt B)

omit [Fintype U] in
private theorem hermitianPart_outer (x y : U → ℂ) :
    hermitianPart (vecMulVec x (star y)) =
      (1 / 2 : ℝ) • (vecMulVec x (star y) + vecMulVec y (star x)) := by
  unfold hermitianPart
  congr 2
  ext i j
  simp only [conjTranspose_apply, vecMulVec_apply, StarMul.star_mul,
    Pi.star_apply, star_star]

private theorem sub_hermitianPart_outer (Q : Matrix U U ℂ) {x y : U → ℂ}
    (hx : (Q - vecMulVec x (star x)).PosSemidef)
    (hy : (Q - vecMulVec y (star y)).PosSemidef) :
    (Q - hermitianPart (vecMulVec x (star y))).PosSemidef := by
  have hident : Q - hermitianPart (vecMulVec x (star y)) =
      (1 / 2 : ℝ) • ((Q - vecMulVec x (star x)) + (Q - vecMulVec y (star y)) +
        vecMulVec (x - y) (star (x - y))) := by
    rw [hermitianPart_outer]
    ext i j
    simp only [sub_apply, smul_apply, add_apply, vecMulVec_apply, Pi.sub_apply,
      star_sub, Pi.star_apply, Complex.real_smul]
    norm_num
    ring
  rw [hident]
  exact ((hx.add hy).add (posSemidef_vecMulVec_self_star _)).smul (by norm_num)

omit [Fintype U] in
private theorem sum_kronecker {V W : Type*} [Fintype V] [Fintype W]
    (A : Matrix U U ℂ) (D : V → Matrix W W ℂ) :
    A ⊗ₖ (∑ v, D v) = ∑ v, A ⊗ₖ D v := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

omit [Fintype U] in
private theorem hermitianPart_kronecker_sum {V W : Type*} [Fintype V] [Fintype W]
    (A : V → Matrix U U ℂ) (D : V → Matrix W W ℂ) (hD : ∀ v, (D v)ᴴ = D v) :
    hermitianPart (∑ v, A v ⊗ₖ D v) = ∑ v, hermitianPart (A v) ⊗ₖ D v := by
  simp_rw [hermitianPart, conjTranspose_sum, conjTranspose_kronecker, hD,
    ← Finset.sum_add_distrib, Finset.smul_sum, smul_kronecker, add_kronecker]

/-- A finite factorization certificate. The relation `conf` includes equality of vertices. -/
structure Certificate {V : Type*} (conf : V → V → Prop) (U : Type*) [Fintype U] where
  x : V → U → ℂ
  y : V → U → ℂ
  Q : Matrix U U ℂ
  positive : Q.PosSemidef
  pairing_self : ∀ v, star (y v) ⬝ᵥ x v = 1
  pairing_zero : ∀ v w, ¬conf v w → star (y v) ⬝ᵥ x w = 0
  x_le : ∀ v, (Q - vecMulVec (x v) (star (x v))).PosSemidef
  y_le : ∀ v, (Q - vecMulVec (y v) (star (y v))).PosSemidef

/-- One-shot message bound for arbitrary PSD decompositions of the common state. -/
theorem Certificate.message_bound {V I W : Type*} [Fintype V] [Fintype I] [Fintype W]
    [DecidableEq U] [DecidableEq W] {conf : V → V → Prop} (C : Certificate conf U)
    (ρ : Matrix W W ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (D : I → V → Matrix W W ℂ) (hD : ∀ i v, (D i v).PosSemidef)
    (hsum : ∀ i, ∑ v, D i v = ρ)
    (hconf : ∀ i j, i ≠ j → ∀ v w, conf v w → D i v * D j w = 0) :
    (Fintype.card I : ℝ) ≤ C.Q.trace.re := by
  classical
  let A (v : V) : Matrix U U ℂ := vecMulVec (C.x v) (star (C.y v))
  let T (i : I) : Matrix (U × W) (U × W) ℂ := ∑ v, A v ⊗ₖ D i v
  have traceA (v : V) : (A v).trace = 1 := by
    change (vecMulVec (C.x v) (star (C.y v))).trace = 1
    rw [trace_vecMulVec, dotProduct_comm, C.pairing_self]
  have traceT (i : I) : (T i).trace = 1 := by
    change (∑ v, A v ⊗ₖ D i v).trace = 1
    simp only [trace_sum, trace_kronecker, traceA, one_mul]
    rw [← trace_sum, hsum, htrace]
  have hzero (i j : I) (hij : i ≠ j) : T i * T j = 0 := by
    change (∑ v, A v ⊗ₖ D i v) * (∑ w, A w ⊗ₖ D j w) = 0
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro w _
    rw [← mul_kronecker_mul]
    by_cases hvw : conf v w
    · rw [hconf i j hij v w hvw, kronecker_zero]
    · have : A v * A w = 0 := by
        simp [A, vecMulVec_mul_vecMulVec, C.pairing_zero v w hvw]
      rw [this, zero_kronecker]
  have hupper (i : I) : (C.Q ⊗ₖ ρ - hermitianPart (T i)).PosSemidef := by
    change (C.Q ⊗ₖ ρ - hermitianPart (∑ v, A v ⊗ₖ D i v)).PosSemidef
    rw [← hsum i, sum_kronecker,
      hermitianPart_kronecker_sum A (D i) (fun v => (hD i v).isHermitian.eq),
      ← Finset.sum_sub_distrib]
    have hterm (v : V) : (C.Q ⊗ₖ D i v - hermitianPart (A v) ⊗ₖ D i v).PosSemidef := by
      rw [← show (C.Q - hermitianPart (A v)) ⊗ₖ D i v =
        C.Q ⊗ₖ D i v - hermitianPart (A v) ⊗ₖ D i v by
        ext a b
        simp only [Matrix.kroneckerMap_apply, sub_apply, sub_mul]]
      exact posSemidef_kronecker (sub_hermitianPart_outer _ (C.x_le v) (C.y_le v)) (hD i v)
    exact Finset.sum_induction _ _ (fun _ _ => Matrix.PosSemidef.add) Matrix.PosSemidef.zero
      (fun v _ => hterm v)
  simpa [traceT, trace_kronecker, htrace] using
    trace_sum_le_of_mul_eq_zero Finset.univ T (C.Q ⊗ₖ ρ) (posSemidef_kronecker C.positive hρ)
      (fun i _ => hupper i) (fun i _ j _ => hzero i j)

private def tensorVector {W : Type*} (x : U → ℂ) (y : W → ℂ) : U × W → ℂ :=
  fun i => x i.1 * y i.2

private theorem pairing_tensorVector {W : Type*} [Fintype W] (x y : U → ℂ) (a b : W → ℂ) :
    star (tensorVector y b) ⬝ᵥ tensorVector x a =
      (star y ⬝ᵥ x) * (star b ⬝ᵥ a) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, tensorVector, StarMul.star_mul]
  simp_rw [show ∀ p q r s : ℂ, (q * p) * (r * s) = (p * r) * (q * s) by
    intros; ring, ← Finset.mul_sum, ← Finset.sum_mul]

omit [Fintype U] in
private theorem outer_tensorVector {W : Type*} (x : U → ℂ) (y : W → ℂ) :
    vecMulVec (tensorVector x y) (star (tensorVector x y)) =
      vecMulVec x (star x) ⊗ₖ vecMulVec y (star y) := by
  ext i j
  simp only [vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply, tensorVector, StarMul.star_mul]
  ring

private theorem kronecker_domination {W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    {A B : Matrix U U ℂ} {C D : Matrix W W ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef)
    (h₁ : (B - A).PosSemidef) (h₂ : (D - C).PosSemidef) :
    (B ⊗ₖ D - A ⊗ₖ C).PosSemidef := by
  have he : B ⊗ₖ D - A ⊗ₖ C = (B - A) ⊗ₖ D + A ⊗ₖ (D - C) := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, sub_apply, add_apply]
    ring
  rw [he]
  exact (posSemidef_kronecker h₁ hD).add (posSemidef_kronecker hA h₂)

/-- The product of two certificates uses the strong product of reflexive relations. -/
noncomputable def Certificate.prod {V V' W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    {conf : V → V → Prop} {conf' : V' → V' → Prop}
    (C : Certificate conf U) (D : Certificate conf' W) :
    Certificate (fun v w : V × V' => conf v.1 w.1 ∧ conf' v.2 w.2) (U × W) where
  x v := tensorVector (C.x v.1) (D.x v.2)
  y v := tensorVector (C.y v.1) (D.y v.2)
  Q := C.Q ⊗ₖ D.Q
  positive := posSemidef_kronecker C.positive D.positive
  pairing_self v := by rw [pairing_tensorVector, C.pairing_self, D.pairing_self, mul_one]
  pairing_zero v w h := by
    rw [pairing_tensorVector]
    classical
    by_cases h₁ : conf v.1 w.1
    · rw [D.pairing_zero _ _ (fun h₂ => h ⟨h₁, h₂⟩), mul_zero]
    · rw [C.pairing_zero _ _ h₁, zero_mul]
  x_le v := by
    rw [outer_tensorVector]
    exact kronecker_domination (posSemidef_vecMulVec_self_star _) D.positive
      (C.x_le _) (D.x_le _)
  y_le v := by
    rw [outer_tensorVector]
    exact kronecker_domination (posSemidef_vecMulVec_self_star _) D.positive
      (C.y_le _) (D.y_le _)

theorem Certificate.prod_trace {V V' W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    {conf : V → V → Prop} {conf' : V' → V' → Prop}
    (C : Certificate conf U) (D : Certificate conf' W) :
    (C.prod D).Q.trace.re = C.Q.trace.re * D.Q.trace.re := by
  change (C.Q ⊗ₖ D.Q).trace.re = _
  have him : C.Q.trace.im = 0 := (Complex.nonneg_iff.mp C.positive.trace_nonneg).2.symm
  simp [trace_kronecker, Complex.mul_re, him]

universe u

/-- Words with right-associated product indexing. -/
def Word (V : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => V × Word V n

instance wordFintype {V : Type u} [Fintype V] : (n : ℕ) → Fintype (Word V n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | n + 1 => by
    letI := wordFintype (V := V) n
    exact inferInstanceAs (Fintype (V × Word V n))

instance wordDecidableEq {V : Type u} [DecidableEq V] : (n : ℕ) → DecidableEq (Word V n)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | n + 1 => by
    letI := wordDecidableEq (V := V) n
    exact inferInstanceAs (DecidableEq (V × Word V n))

/-- Two words are confusable exactly when every coordinate is confusable. -/
def wordConf {V : Type*} (conf : V → V → Prop) : (n : ℕ) → Word V n → Word V n → Prop
  | 0, _, _ => True
  | n + 1, v, w => conf v.1 w.1 ∧ wordConf conf n v.2 w.2

omit [Fintype U] in
private theorem word_zero_outer [DecidableEq U] :
    vecMulVec (fun _ : Word U 0 => (1 : ℂ)) (star (fun _ : Word U 0 => (1 : ℂ))) = 1 := by
  letI : Subsingleton (Word U 0) := inferInstanceAs (Subsingleton PUnit)
  ext i j
  obtain rfl : i = j := Subsingleton.elim _ _
  simp [vecMulVec_apply]

noncomputable def Certificate.power {V : Type*} [DecidableEq U] {conf : V → V → Prop}
    (C : Certificate conf U) : (n : ℕ) → Certificate (wordConf conf n) (Word U n)
  | 0 => {
    x := fun _ _ => 1
    y := fun _ _ => 1
    Q := 1
    positive := .one
    pairing_self := fun _ => by simp [dotProduct, Word]
    pairing_zero := fun _ _ h => (h trivial).elim
    x_le := fun _ => by rw [word_zero_outer, sub_self]; exact .zero
    y_le := fun _ => by rw [word_zero_outer, sub_self]; exact .zero
  }
  | n + 1 => C.prod (C.power n)

theorem Certificate.power_trace {V : Type*} [DecidableEq U] {conf : V → V → Prop}
    (C : Certificate conf U) (n : ℕ) : (C.power n).Q.trace.re = C.Q.trace.re ^ n := by
  induction n with
  | zero => simp [Certificate.power, Word, Matrix.trace]
  | succ n ih =>
    change (C.prod (C.power n)).Q.trace.re = _
    rw [Certificate.prod_trace, ih, pow_succ']

/-- The bound is valid for each block length with independent choices of state and POVMs. -/
theorem Certificate.block_message_bound {V I W : Type*} [Fintype V] [Fintype I] [Fintype W]
    [DecidableEq U] [DecidableEq W] {conf : V → V → Prop} (C : Certificate conf U) (n : ℕ)
    (ρ : Matrix W W ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (D : I → Word V n → Matrix W W ℂ) (hD : ∀ i v, (D i v).PosSemidef)
    (hsum : ∀ i, ∑ v, D i v = ρ)
    (hconf : ∀ i j, i ≠ j → ∀ v w, wordConf conf n v w → D i v * D j w = 0) :
    (Fintype.card I : ℝ) ≤ C.Q.trace.re ^ n := by
  rw [← C.power_trace n]
  exact (C.power n).message_bound ρ hρ htrace D hD hsum hconf

end QuantumOpen.CapacityTraceBound
