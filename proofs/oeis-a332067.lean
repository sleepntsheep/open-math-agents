import OMAStatements.S_oeis_a332067

-- Problem: A332067: a(n) is the square spiral number of the initial digit of the number placed at the n-th move of the Prime scrabble game: placing in
-- Upstream: formal-conjectures statements/oeis-a332067.lean:0 (declaration OMA.S_oeis_a332067.main)
-- Credit: @sleepntsheep (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a332067 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332067.main := by
  intro moves filled cell t d hpos hinj hall hdisj hfill hcell hseg
  have hmono : ∀ s, t ≤ s → filled t ⊆ filled s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [hfill n]
      exact ih.trans Set.subset_union_left
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hcell
  | succ n hn ih =>
    rw [hfill n]
    rintro (h | h)
    · exact ih h
    · have hd : Disjoint (filled t) (moves n).cells :=
        Disjoint.mono_left (hmono n hn) (hdisj n)
      have hlen : (Nat.digits 10 (moves n).value).length ≤ d :=
        hseg (moves n).start (moves n).vertical _ h hd
      have hlt : (moves n).value < 10 ^ d :=
        lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
          (Nat.pow_le_pow_right (by norm_num) hlen)
      obtain ⟨s', hs', hv⟩ := hall (moves n).value (hpos n) hlt
      have : s' = n := hinj hv
      omega
