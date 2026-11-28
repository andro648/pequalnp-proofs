import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56947 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180529 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 14]⟩], 15⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
