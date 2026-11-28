import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56490 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (49817 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 13]⟩], 14⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
