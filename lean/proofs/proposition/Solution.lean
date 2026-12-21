-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Words.Episturmian.DiophantineExponentCriterion

open D5.S1.Words.Episturmian

theorem Bridge.palClosure_eq {d : Nat} (w : List (Fin d)) :
    peltomakiPalClosure w = MorphicDecomposition.palClosure w := rfl

theorem Bridge.central_eq {d : Nat} (Delta : Nat → Fin d) (k : Nat) :
    peltomakiCentral Delta k = MorphicDecomposition.central Delta k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show peltomakiPalClosure (peltomakiCentral Delta k ++ [Delta k]) =
        MorphicDecomposition.palClosure (MorphicDecomposition.central Delta k ++ [Delta k])
      rw [ih, Bridge.palClosure_eq]

theorem Bridge.standard_eq {d : Nat} (Delta : Nat → Fin d) :
    peltomakiStandardWord Delta = MorphicDecomposition.cDelta Delta := by
  funext n
  unfold peltomakiStandardWord MorphicDecomposition.cDelta
  simp only [List.get_eq_getElem, Bridge.central_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro d Delta t hlang haper
  have hL : ∀ x : Nat → Fin d, peltomakiLanguage x = MorphicDecomposition.Lang x :=
    fun _ => rfl
  have hD : peltomakiDio t = MorphicDecomposition.dio t := rfl
  have hB : peltomakiBoundedPartialQuotients Delta = MorphicDecomposition.BoundedPQ Delta := rfl
  rw [hD, hB]
  rw [hL, hL, Bridge.standard_eq] at hlang
  exact DiophantineExponentCriterion.result d Delta t hlang haper
