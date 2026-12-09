import Mathlib

private theorem peltomakiPalindromeExtensionExists {d : Nat} (w : List (Fin d)) :
    ∃ n : Nat, ∃ p : List (Fin d), w <+: p ∧ List.Palindrome p ∧ p.length = n := by
  exact ⟨_, w ++ w.reverse, List.prefix_append _ _, List.Palindrome.append_reverse w, rfl⟩

/-- The shortest palindrome having w as a prefix. -/
noncomputable def peltomakiPalClosure {d : Nat} (w : List (Fin d)) : List (Fin d) := by
  classical
  exact Classical.choose (Nat.find_spec (peltomakiPalindromeExtensionExists w))

private theorem peltomakiPalClosurePrefix {d : Nat} (w : List (Fin d)) :
    w <+: peltomakiPalClosure w := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (peltomakiPalindromeExtensionExists w))).1

/-- The central words obtained by successive right palindromic closures. -/
noncomputable def peltomakiCentral {d : Nat} (Delta : Nat → Fin d) : Nat → List (Fin d)
  | 0 => []
  | k + 1 => peltomakiPalClosure (peltomakiCentral Delta k ++ [Delta k])

private theorem peltomakiCentralLength {d : Nat} (Delta : Nat → Fin d) (k : Nat) :
    k ≤ (peltomakiCentral Delta k).length := by
  induction k with
  | zero => simp [peltomakiCentral]
  | succ k ih =>
      have hlen := (peltomakiPalClosurePrefix (peltomakiCentral Delta k ++ [Delta k])).length_le
      simp only [List.length_append, List.length_singleton] at hlen
      change k + 1 ≤ (peltomakiPalClosure (peltomakiCentral Delta k ++ [Delta k])).length
      omega

/-- The standard episturmian word with directive word Delta. -/
noncomputable def peltomakiStandardWord {d : Nat} (Delta : Nat → Fin d) (n : Nat) : Fin d :=
  (peltomakiCentral Delta (n + 1)).get
    ⟨n, by
      have h := peltomakiCentralLength Delta (n + 1)
      omega⟩

/-- The set of finite contiguous factors of x. -/
def peltomakiLanguage {d : Nat} (x : Nat → Fin d) : Set (List (Fin d)) :=
  {w | ∃ i, ∀ j : Fin w.length, w.get j = x (i + j.val)}

/-- A uniformly bounded distance from each position to a different letter. -/
def peltomakiBoundedPartialQuotients {d : Nat} (Delta : Nat → Fin d) : Prop :=
  ∃ B, ∀ i, ∃ j < B, Delta (i + j) ≠ Delta i

/-- The prefix of x of length n. -/
def peltomakiPrefix {d : Nat} (x : Nat → Fin d) (n : Nat) : List (Fin d) :=
  (List.range n).map (fun j => x (0 + j))

/-- The length-ell prefix of the infinite repetition of a nonempty finite word. -/
def peltomakiFractionalPower {d : Nat} (V : List (Fin d)) (hV : V ≠ []) (ell : Nat) :
    List (Fin d) :=
  (List.range ell).map (fun i => V.get ⟨i % V.length,
    Nat.mod_lt _ (List.length_pos_iff.mpr hV)⟩)

/-- The prefix ratio can reach rho on arbitrarily long prefixes. -/
def peltomakiDioAdmissible {d : Nat} (x : Nat → Fin d) (rho : NNReal) : Prop :=
  ∀ L : Nat, ∃ U V : List (Fin d), ∃ ell : Nat, ∃ hV : V ≠ [],
    V.length ≤ ell ∧ U.length + ell ≥ L ∧
    peltomakiPrefix x (U.length + ell) = U ++ peltomakiFractionalPower V hV ell ∧
    (U.length + ell : Real) / (U.length + V.length) ≥ (rho : Real)

/-- The Diophantine exponent of x, with infinity allowed. -/
noncomputable def peltomakiDio {d : Nat} (x : Nat → Fin d) : ENNReal :=
  ⨆ (rho : NNReal) (_ : peltomakiDioAdmissible x rho), (rho : ENNReal)

/-- Peltomäki's Conjecture 8.4 for all aperiodic episturmian words. -/
def wishpool_target_prop : Prop :=
  ∀ (d : Nat) (Delta t : Nat → Fin d),
    peltomakiLanguage t = peltomakiLanguage (peltomakiStandardWord Delta) →
    (¬ ∃ N p, 0 < p ∧ ∀ n ≥ N, t (n + p) = t n) →
    (peltomakiDio t < ⊤ ↔ peltomakiBoundedPartialQuotients Delta)
