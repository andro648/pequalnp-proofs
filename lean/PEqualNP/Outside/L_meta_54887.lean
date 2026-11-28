import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54887 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (18095 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [14]⟩], 15⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
