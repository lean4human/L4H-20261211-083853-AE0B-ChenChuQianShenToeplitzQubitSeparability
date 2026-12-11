import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ coefficients : Fin (d + 1) → ℝ,
    let dicke : Fin (d + 1) → (Fin d → Fin 2) → ℂ := fun j word =>
      if (Finset.univ.filter (fun k => word k = 0)).card = j.val then
        (↑(Real.sqrt (Nat.choose d j.val : ℝ)) : ℂ)⁻¹
      else 0
    let offset : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) := fun i j =>
      if i.val ≤ j.val then
        ⟨j.val - i.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else
        ⟨i.val - j.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    let ρ : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ := fun u w =>
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (coefficients (offset i j) : ℂ) * dicke i u * star (dicke j w)
    ρ.PosSemidef → Matrix.trace ρ = 1 →
      ∃ (m : ℕ) (weights : Fin m → ℝ) (vectors : Fin m → Fin d → Fin 2 → ℂ),
        (∀ s, 0 < weights s) ∧ (∑ s, weights s) = 1 ∧
        (∀ s k, (∑ j, Complex.normSq (vectors s k j)) = 1) ∧
        ∀ u w, ρ u w = ∑ s, (weights s : ℂ) *
          ((∏ k, vectors s k (u k)) * star (∏ k, vectors s k (w k)))
