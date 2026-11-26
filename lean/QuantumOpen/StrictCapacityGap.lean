import QuantumOpen.CapacityQuadrangle

open scoped BigOperators ComplexOrder
open Matrix QuantumOpen.CapacityTraceBound QuantumOpen.CapacityQuadrangle

namespace CapacityReview

abbrev Bob (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def Code (n m d : ℕ) : Prop :=
  ∃ (ρ : Bob d) (D : Fin m → Word Vertex n → Bob d),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (∀ i v, (D i v).PosSemidef) ∧ (∀ i, ∑ v, D i v = ρ) ∧
    ∀ i j, i ≠ j → ∀ v w, wordConf conf n v w → D i v * D j w = 0

def rates : Set ℝ := {r | ∃ n m d : ℕ, 0 < n ∧ 0 < m ∧ 0 < d ∧
  Code n m d ∧ r = (m : ℝ) ^ ((n : ℝ)⁻¹)}

def objectives : Set ℝ := {t | ∃ X : Mat, ThetaFeasible X ∧ t = (J * X).trace.re}

private theorem one_code : Code 1 1 1 := by
  classical
  let v₀ : Word Vertex 1 := ((0 : Vertex), PUnit.unit)
  let D : Fin 1 → Word Vertex 1 → Bob 1 := fun _ v => if v = v₀ then 1 else 0
  refine ⟨1, D, .one, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace]
  · intro i v
    by_cases h : v = v₀
    · simpa only [D, if_pos h] using (Matrix.PosSemidef.one : (1 : Bob 1).PosSemidef)
    · simpa only [D, if_neg h] using (Matrix.PosSemidef.zero : (0 : Bob 1).PosSemidef)
  · intro i
    simp [D]
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim

theorem rate_le : sSup rates ≤ (136 / 5 : ℝ) := by
  apply csSup_le
  · refine ⟨1, 1, 1, 1, by decide, by decide, by decide, one_code, ?_⟩
    norm_num
  · rintro _ ⟨n, m, d, hn, _, _, ⟨ρ, D, hp, ht, hD, hs, hz⟩, rfl⟩
    simpa only [Fintype.card_fin] using
      (block_rate_bound (Nat.ne_of_gt hn) ρ hp ht D hD hs hz)

theorem lovasz_eq : sSup objectives = 28 := by
  obtain ⟨⟨X, hX, hv⟩, hu⟩ := lovasz_sdp_optimum
  have member : (28 : ℝ) ∈ objectives := ⟨X, hX, hv.symm⟩
  have upper : ∀ v ∈ objectives, v ≤ (28 : ℝ) := by
    rintro _ ⟨Y, hY, rfl⟩
    exact hu Y hY
  exact le_antisymm (csSup_le ⟨28, member⟩ upper) (le_csSup ⟨28, upper⟩ member)

theorem strict_capacity_gap : sSup rates < sSup objectives := by
  rw [lovasz_eq]
  exact lt_of_le_of_lt rate_le strict_gap

#print axioms strict_capacity_gap
end CapacityReview
