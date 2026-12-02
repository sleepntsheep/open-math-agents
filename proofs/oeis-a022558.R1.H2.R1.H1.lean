import OMAReductions.R_oeis_a022558_R1_H2_R1
import Mathlib

/-!
Shared infrastructure: permutations of `Fin n` as lists of naturals, pattern occurrence as
sublists with the same relative order, and the class `C = Av(2143, 415263)`.
-/

namespace A022558C

open OMA.S_oeis_a022558

/-- `s` and `t` have the same length and the same relative order. -/
def SameOrd (s t : List ℕ) : Prop :=
  s.length = t.length ∧ ∀ i j (hi : i < s.length) (hj : j < s.length)
    (hi' : i < t.length) (hj' : j < t.length), (s[i] < s[j] ↔ t[i] < t[j])

/-- `pat` occurs in `l`. -/
def Occ (pat l : List ℕ) : Prop := ∃ s, s.Sublist l ∧ SameOrd s pat

def P1 : List ℕ := [2, 1, 4, 3]
def P2 : List ℕ := [4, 1, 5, 2, 6, 3]

/-- membership in `C` -/
def InC (l : List ℕ) : Prop := ¬ Occ P1 l ∧ ¬ Occ P2 l

/-- the first `w` entries increase -/
def IncPre (w : ℕ) (l : List ℕ) : Prop :=
  ∀ i j (hij : i < j) (hj : j < w) (hjl : j < l.length), l[i]'(by omega) < l[j]

/-- the list of values of a permutation -/
def L {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i : Fin n => (p i).1)

lemma L_length {n : ℕ} (p : Equiv.Perm (Fin n)) : (L p).length = n := List.length_ofFn

lemma L_getElem {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < (L p).length) :
    (L p)[i] = (p ⟨i, by rw [L_length] at hi; exact hi⟩).1 := by
  simp [L]

/-! ### Bridge between `AvoidsPattern` and `Occ` -/

lemma avoids_iff {n k : ℕ} (p : Equiv.Perm (Fin n)) (pat : Fin k → ℕ) :
    AvoidsPattern p pat ↔ ¬ Occ (List.ofFn pat) (L p) := by
  unfold AvoidsPattern Occ
  constructor
  · intro hav ⟨s, hsub, hlen, hord⟩
    apply hav
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    have hsk : s.length = k := by rw [hlen, List.length_ofFn]
    have hLn : (L p).length = n := L_length p
    let g : Fin k ↪o Fin n :=
      ((Fin.castOrderIso hsk.symm).toOrderEmbedding.trans f).trans
        (Fin.castOrderIso hLn).toOrderEmbedding
    refine ⟨g, fun i j => ?_⟩
    have hgi : ∀ a : Fin k, ((p (g a)).1) = s[a.1]'(by omega) := by
      intro a
      have := hf (Fin.cast hsk.symm a)
      simp only [List.get_eq_getElem, Fin.val_cast] at this
      rw [this, L_getElem]
      rfl
    rw [Fin.lt_def, hgi, hgi]
    have := hord i.1 j.1 (by omega) (by omega) (by simp) (by simp)
    simpa using this
  · rintro hno ⟨g, hg⟩
    apply hno
    refine ⟨List.ofFn (fun a : Fin k => (p (g a)).1), ?_, ?_⟩
    · rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      have hLn : (L p).length = n := L_length p
      refine ⟨((Fin.castOrderIso (List.length_ofFn)).toOrderEmbedding.trans g).trans
        (Fin.castOrderIso hLn.symm).toOrderEmbedding, fun a => ?_⟩
      simp [L]
      rfl
    · refine ⟨by simp, fun i j hi hj _ _ => ?_⟩
      simp only [List.getElem_ofFn]
      have := hg ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
      rw [Fin.lt_def] at this
      exact this

/-! ### Counting permutations through lists -/

lemma perm_range_iff {n : ℕ} (l : List ℕ) :
    l.Perm (List.range n) ↔ l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n := by
  constructor
  · intro hp
    exact ⟨hp.length_eq.trans (List.length_range), hp.nodup_iff.mpr List.nodup_range,
      fun x hx => List.mem_range.mp (hp.mem_iff.mp hx)⟩
  · rintro ⟨hlen, hnd, hlt⟩
    refine List.perm_ext_iff_of_nodup hnd List.nodup_range |>.mpr ?_
    have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hcard : (Finset.range n).card ≤ l.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
    have hset : l.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub hcard
    intro x
    rw [← List.mem_toFinset, hset, Finset.mem_range, List.mem_range]

lemma L_perm {n : ℕ} (p : Equiv.Perm (Fin n)) : (L p).Perm (List.range n) := by
  rw [perm_range_iff]
  refine ⟨L_length p, ?_, ?_⟩
  · exact List.nodup_ofFn.mpr (fun a b h => p.injective (Fin.ext h))
  · intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact (p i).isLt

lemma L_injective {n : ℕ} : Function.Injective (L (n := n)) := by
  intro p q h
  ext i
  have := congrArg (fun l : List ℕ => l[i.1]?) h
  simpa [L] using this

lemma L_surj {n : ℕ} (l : List ℕ) (hl : l.Perm (List.range n)) : ∃ p : Equiv.Perm (Fin n), L p = l := by
  have hpr := (perm_range_iff l).mp hl
  let f : Fin n → Fin n := fun i => ⟨l[i.1]'(by omega), hpr.2.2 _ (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have : l[i.1]'(by omega) = l[j.1]'(by omega) := congrArg Fin.val hij
    exact Fin.ext (hpr.2.1.getElem_inj_iff.mp this)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩), ?_⟩
  apply List.ext_getElem
  · simp [L, hpr.1]
  · intro k hk1 hk2
    simp [L, f]

/-- The set of permutations of `range n`, as lists. -/
noncomputable def Perms (n : ℕ) : Finset (List ℕ) := (List.range n).permutations.toFinset

lemma mem_Perms {n : ℕ} {l : List ℕ} : l ∈ Perms n ↔ l.Perm (List.range n) := by
  simp [Perms, List.mem_permutations]

lemma card_eq {n : ℕ} (R : List ℕ → Prop) [DecidablePred R] :
    Nat.card {p : Equiv.Perm (Fin n) // R (L p)} = ((Perms n).filter R).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun p => ⟨L p.1, Finset.mem_filter.mpr ⟨mem_Perms.mpr (L_perm p.1), p.2⟩⟩) ⟨?_, ?_⟩
  · intro p q h
    exact Subtype.ext (L_injective (congrArg Subtype.val h))
  · rintro ⟨l, hl⟩
    obtain ⟨hp, hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨p, rfl⟩ := L_surj l (mem_Perms.mp hp)
    exact ⟨⟨p, hR⟩, rfl⟩

end A022558C

/-! List lemmas: invariance of occurrences under monotone relabelling, appending and prepending. -/

namespace A022558C

lemma sameOrd_map {f : ℕ → ℕ} (hf : StrictMono f) {s t : List ℕ} :
    SameOrd (s.map f) t ↔ SameOrd s t := by
  unfold SameOrd
  simp [hf.lt_iff_lt]

lemma occ_map {f : ℕ → ℕ} (hf : StrictMono f) {pat l : List ℕ} :
    Occ pat (l.map f) ↔ Occ pat l := by
  constructor
  · rintro ⟨s, hs, ho⟩
    obtain ⟨s', hs', rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨s', hs', (sameOrd_map hf).mp ho⟩
  · rintro ⟨s, hs, ho⟩
    exact ⟨s.map f, hs.map f, (sameOrd_map hf).mpr ho⟩

lemma occ_mono {pat l l' : List ℕ} (h : l.Sublist l') : Occ pat l → Occ pat l' := by
  rintro ⟨s, hs, ho⟩
  exact ⟨s, hs.trans h, ho⟩

lemma inC_map {f : ℕ → ℕ} (hf : StrictMono f) {l : List ℕ} : InC (l.map f) ↔ InC l := by
  unfold InC; rw [occ_map hf, occ_map hf]

lemma inC_of_sublist {l l' : List ℕ} (h : l.Sublist l') : InC l' → InC l := by
  rintro ⟨h1, h2⟩
  exact ⟨fun o => h1 (occ_mono h o), fun o => h2 (occ_mono h o)⟩

lemma SameOrd.lt {s t : List ℕ} (h : SameOrd s t) {i j : ℕ} (hi : i < t.length) (hj : j < t.length)
    (hlt : t[i] < t[j]) : s[i]'(h.1 ▸ hi) < s[j]'(h.1 ▸ hj) :=
  (h.2 i j _ _ hi hj).mpr hlt

lemma sublist_append_single {s l : List ℕ} {x : ℕ} (h : s.Sublist (l ++ [x])) :
    s.Sublist l ∨ ∃ s', s = s' ++ [x] ∧ s'.Sublist l := by
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, rfl, hr⟩
  · rw [List.sublist_nil] at h2
    subst h2
    left
    simpa using h1
  · rw [List.sublist_nil] at hr
    subst hr
    right
    exact ⟨l1, rfl, h1⟩

/-- An occurrence of `P1` or `P2` ending at an appended letter `x` has two earlier letters
`a < b < x`. -/
lemma last_two {s : List ℕ} {x : ℕ} {P : List ℕ} (hP : P = P1 ∨ P = P2)
    (h : SameOrd (s ++ [x]) P) : ∃ a ∈ s, ∃ b ∈ s, a < b ∧ b < x := by
  have hlen := h.1
  rcases hP with rfl | rfl
  · simp [P1] at hlen
    have h10 := h.lt (i := 1) (j := 0) (by simp [P1]) (by simp [P1]) (by simp [P1])
    have h03 := h.lt (i := 0) (j := 3) (by simp [P1]) (by simp [P1]) (by simp [P1])
    refine ⟨s[1], List.getElem_mem _, s[0], List.getElem_mem _, ?_, ?_⟩
    · simpa [List.getElem_append_left, hlen] using h10
    · simpa [List.getElem_append, hlen] using h03
  · simp [P2] at hlen
    have h13 := h.lt (i := 1) (j := 3) (by simp [P2]) (by simp [P2]) (by simp [P2])
    have h35 := h.lt (i := 3) (j := 5) (by simp [P2]) (by simp [P2]) (by simp [P2])
    refine ⟨s[1], List.getElem_mem _, s[3], List.getElem_mem _, ?_, ?_⟩
    · simpa [List.getElem_append_left, hlen] using h13
    · simpa [List.getElem_append, hlen] using h35

/-- An occurrence of `P1` or `P2` starting at a prepended letter `x` has a later smaller letter. -/
lemma first_one {s : List ℕ} {x : ℕ} {P : List ℕ} (hP : P = P1 ∨ P = P2)
    (h : SameOrd (x :: s) P) : ∃ a ∈ s, a < x := by
  have hlen := h.1
  rcases hP with rfl | rfl
  · simp [P1] at hlen
    have h10 := h.lt (i := 1) (j := 0) (by simp [P1]) (by simp [P1]) (by simp [P1])
    exact ⟨s[0], List.getElem_mem _, by simpa using h10⟩
  · simp [P2] at hlen
    have h10 := h.lt (i := 1) (j := 0) (by simp [P2]) (by simp [P2]) (by simp [P2])
    exact ⟨s[0], List.getElem_mem _, by simpa using h10⟩

lemma occ_append_single {P l : List ℕ} {x : ℕ} (hP : P = P1 ∨ P = P2) (h : Occ P (l ++ [x])) :
    Occ P l ∨ ∃ a ∈ l, ∃ b ∈ l, a < b ∧ b < x := by
  obtain ⟨s, hs, ho⟩ := h
  rcases sublist_append_single hs with hs | ⟨s', rfl, hs'⟩
  · exact Or.inl ⟨s, hs, ho⟩
  · obtain ⟨a, ha, b, hb, hab, hbx⟩ := last_two hP ho
    exact Or.inr ⟨a, hs'.subset ha, b, hs'.subset hb, hab, hbx⟩

lemma occ_cons {P l : List ℕ} {x : ℕ} (hP : P = P1 ∨ P = P2) (h : Occ P (x :: l)) :
    Occ P l ∨ ∃ a ∈ l, a < x := by
  obtain ⟨s, hs, ho⟩ := h
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
  · exact Or.inl ⟨s, hs, ho⟩
  · obtain ⟨a, ha, hax⟩ := first_one hP ho
    exact Or.inr ⟨a, hr.subset ha, hax⟩

/-- Appending a letter with no two smaller letters `a < b` before it keeps `C`. -/
lemma inC_append_iff {l : List ℕ} {x : ℕ} (hx : ¬ ∃ a ∈ l, ∃ b ∈ l, a < b ∧ b < x) :
    InC (l ++ [x]) ↔ InC l := by
  constructor
  · exact inC_of_sublist (List.sublist_append_left l [x])
  · rintro ⟨h1, h2⟩
    refine ⟨fun o => ?_, fun o => ?_⟩
    · rcases occ_append_single (Or.inl rfl) o with o | o
      exacts [h1 o, hx o]
    · rcases occ_append_single (Or.inr rfl) o with o | o
      exacts [h2 o, hx o]

/-- Prepending a global minimum keeps `C`. -/
lemma inC_cons_iff {l : List ℕ} {x : ℕ} (hx : ∀ a ∈ l, x < a) :
    InC (x :: l) ↔ InC l := by
  constructor
  · exact inC_of_sublist (List.sublist_cons_self x l)
  · rintro ⟨h1, h2⟩
    refine ⟨fun o => ?_, fun o => ?_⟩
    · rcases occ_cons (Or.inl rfl) o with o | ⟨a, ha, hax⟩
      exacts [h1 o, absurd (hx a ha) (by omega)]
    · rcases occ_cons (Or.inr rfl) o with o | ⟨a, ha, hax⟩
      exacts [h2 o, absurd (hx a ha) (by omega)]

/-! ### Increasing prefixes -/

lemma incPre_zero (l : List ℕ) : IncPre 0 l := fun _ _ _ hj _ => absurd hj (by omega)

lemma incPre_append {l r : List ℕ} {w : ℕ} (hw : w ≤ l.length) :
    IncPre w (l ++ r) ↔ IncPre w l := by
  constructor
  · intro h i j hij hj hjl
    have := h i j hij hj (by simp; omega)
    rwa [List.getElem_append_left, List.getElem_append_left] at this
  · intro h i j hij hj hjl
    rw [List.getElem_append_left, List.getElem_append_left]
    exact h i j hij hj (by omega)

lemma incPre_map {f : ℕ → ℕ} (hf : StrictMono f) {l : List ℕ} {w : ℕ} :
    IncPre w (l.map f) ↔ IncPre w l := by
  constructor
  · intro h i j hij hj hjl
    have := h i j hij hj (by simpa using hjl)
    simpa [hf.lt_iff_lt] using this
  · intro h i j hij hj hjl
    simp only [List.getElem_map]
    exact hf (h i j hij hj (by simpa using hjl))

lemma incPre_cons_min {l : List ℕ} {x w : ℕ} (hx : ∀ a ∈ l, x < a) :
    IncPre (w + 1) (x :: l) ↔ IncPre w l := by
  constructor
  · intro h i j hij hj hjl
    have := h (i + 1) (j + 1) (by omega) (by omega) (by simp; omega)
    simpa using this
  · intro h i j hij hj hjl
    rcases i with _ | i
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hx _ (List.getElem_mem _)
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_succ]
        exact h i j (by omega) (by omega) (by simp at hjl; omega)

end A022558C

namespace A022558H1

open A022558C

/-! Shapes of occurrences -/

lemma sameOrd_P1 {s : List ℕ} : SameOrd s P1 ↔
    ∃ a b c d, s = [a, b, c, d] ∧ b < a ∧ a < d ∧ d < c := by
  constructor
  · intro h
    have hlen := h.1
    match s, hlen with
    | [a, b, c, d], _ =>
      have h10 := h.lt (i := 1) (j := 0) (by simp [P1]) (by simp [P1]) (by simp [P1])
      have h03 := h.lt (i := 0) (j := 3) (by simp [P1]) (by simp [P1]) (by simp [P1])
      have h32 := h.lt (i := 3) (j := 2) (by simp [P1]) (by simp [P1]) (by simp [P1])
      exact ⟨a, b, c, d, rfl, by simpa using h10, by simpa using h03, by simpa using h32⟩
  · rintro ⟨a, b, c, d, rfl, h1, h2, h3⟩
    refine ⟨by simp [P1], fun i j hi hj _ _ => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [P1] <;> omega

lemma sameOrd_P2 {s : List ℕ} : SameOrd s P2 ↔
    ∃ a b c d e f, s = [a, b, c, d, e, f] ∧ b < d ∧ d < f ∧ f < a ∧ a < c ∧ c < e := by
  constructor
  · intro h
    have hlen := h.1
    match s, hlen with
    | [a, b, c, d, e, f], _ =>
      have h1 := h.lt (i := 1) (j := 3) (by simp [P2]) (by simp [P2]) (by simp [P2])
      have h2 := h.lt (i := 3) (j := 5) (by simp [P2]) (by simp [P2]) (by simp [P2])
      have h3 := h.lt (i := 5) (j := 0) (by simp [P2]) (by simp [P2]) (by simp [P2])
      have h4 := h.lt (i := 0) (j := 2) (by simp [P2]) (by simp [P2]) (by simp [P2])
      have h5 := h.lt (i := 2) (j := 4) (by simp [P2]) (by simp [P2]) (by simp [P2])
      exact ⟨a, b, c, d, e, f, rfl, by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4, by simpa using h5⟩
  · rintro ⟨a, b, c, d, e, f, rfl, h1, h2, h3, h4, h5⟩
    refine ⟨by simp [P2], fun i j hi hj _ _ => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [P2] <;> omega

lemma snoc3 {s : List ℕ} {x a b c d : ℕ} (h : s ++ [x] = [a, b, c, d]) :
    s = [a, b, c] ∧ x = d := by
  have h' : s ++ [x] = [a, b, c] ++ [d] := h
  rw [List.append_inj_left' h' rfl] at h'
  simp at h'
  refine ⟨List.append_inj_left' h rfl, h'⟩


lemma snoc_eq {s l : List ℕ} {x y : ℕ} (h : s ++ [x] = l ++ [y]) : s = l ∧ x = y := by
  have h1 := List.append_inj_left' h rfl
  subst h1
  simpa using h

lemma last_not_max {s : List ℕ} {x : ℕ} {P : List ℕ} (hP : P = P1 ∨ P = P2)
    (h : SameOrd (s ++ [x]) P) : ∃ b ∈ s, x < b := by
  rcases hP with rfl | rfl
  · obtain ⟨a, b, c, d, he, h1, h2, h3⟩ := sameOrd_P1.mp h
    obtain ⟨rfl, rfl⟩ := snoc_eq (l := [a, b, c]) he
    exact ⟨c, by simp, h3⟩
  · obtain ⟨a, b, c, d, e, f, he, h1, h2, h3, h4, h5⟩ := sameOrd_P2.mp h
    obtain ⟨rfl, rfl⟩ := snoc_eq (l := [a, b, c, d, e]) he
    exact ⟨e, by simp, by omega⟩

lemma maxPen {u v P : List ℕ} {y : ℕ} (hP : P = P1 ∨ P = P2) (h : SameOrd (u ++ v) P)
    (hy : y ∈ u) (hv : ∀ z ∈ v, z < y) : v.length ≤ 1 := by
  by_contra hlt
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hl := h.1
  rcases hP with rfl | rfl
  · simp only [P1, List.length_append, List.length_cons, List.length_nil] at hl
    have key := h.lt (i := i) (j := 2) (by simp [P1]; omega) (by simp [P1])
      (by have : i < 2 := by omega
          interval_cases i <;> simp [P1])
    rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at key
    exact absurd (hv v[2 - u.length] (List.getElem_mem _)) (by omega)
  · simp only [P2, List.length_append, List.length_cons, List.length_nil] at hl
    have key := h.lt (i := i) (j := 4) (by simp [P2]; omega) (by simp [P2])
      (by have : i < 4 := by omega
          interval_cases i <;> simp [P2])
    rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at key
    exact absurd (hv v[4 - u.length] (List.getElem_mem _)) (by omega)

lemma swap_last {s P : List ℕ} {t k : ℕ} (hP : P = P1 ∨ P = P2) (h : SameOrd (s ++ [t]) P)
    (htk : t < k) (hne : ∀ x ∈ s, x ≠ k) (hy : ∃ y ∈ s, k < y)
    (hpw : (s.filter (· < k)).Pairwise (· < ·)) : SameOrd (s ++ [k]) P := by
  obtain ⟨y, hys, hy⟩ := hy
  rcases hP with rfl | rfl
  · obtain ⟨a, b, c, d, he, h1, h2, h3⟩ := sameOrd_P1.mp h
    obtain ⟨rfl, rfl⟩ := snoc_eq (l := [a, b, c]) he
    simp at hys
    exact sameOrd_P1.mpr ⟨a, b, c, k, rfl, by omega, by omega, by omega⟩
  · obtain ⟨a, b, c, d, e, f, he, h1, h2, h3, h4, h5⟩ := sameOrd_P2.mp h
    obtain ⟨rfl, rfl⟩ := snoc_eq (l := [a, b, c, d, e]) he
    simp at hys hne
    rw [List.pairwise_filter] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, decide_eq_true_eq, List.Pairwise.nil, and_true] at hpw
    have ha : k < a := by
      rcases Nat.lt_or_gt_of_ne hne.1 with hh | hh
      · exact absurd (hpw.1.1 hh (by omega)) (by omega)
      · exact hh
    have hc : k < c := by
      rcases Nat.lt_or_gt_of_ne hne.2.2.1 with hh | hh
      · exact absurd (hpw.2.2.1.1 hh (by omega)) (by omega)
      · exact hh
    exact sameOrd_P2.mpr ⟨a, b, c, d, e, k, rfl, by omega, by omega, by omega, by omega, by omega⟩

lemma inC_append_max {q : List ℕ} {x : ℕ} (hx : ∀ a ∈ q, a < x) : InC (q ++ [x]) ↔ InC q := by
  constructor
  · exact inC_of_sublist (List.sublist_append_left q [x])
  · rintro ⟨h1, h2⟩
    have key : ∀ P, (P = P1 ∨ P = P2) → ¬ Occ P q → ¬ Occ P (q ++ [x]) := by
      rintro P hP hq ⟨s, hs, ho⟩
      rcases sublist_append_single hs with hs | ⟨s', rfl, hs'⟩
      · exact hq ⟨s, hs, ho⟩
      · obtain ⟨b, hb, hxb⟩ := last_not_max hP ho
        exact absurd (hx b (hs'.subset hb)) (by omega)
    exact ⟨key P1 (Or.inl rfl) h1, key P2 (Or.inr rfl) h2⟩

lemma inC_range (n : ℕ) : InC (List.range n) := by
  have key : ∀ P, (P = P1 ∨ P = P2) → ¬ Occ P (List.range n) := by
    rintro P hP ⟨s, hs, ho⟩
    have hpw : s.Pairwise (· < ·) := (List.pairwise_lt_range).sublist hs
    rcases hP with rfl | rfl
    · obtain ⟨a, b, c, d, rfl, h1, h2, h3⟩ := sameOrd_P1.mp ho
      simp at hpw
      omega
    · obtain ⟨a, b, c, d, e, f, rfl, h1, h2, h3, h4, h5⟩ := sameOrd_P2.mp ho
      simp at hpw
      omega
  exact ⟨key P1 (Or.inl rfl), key P2 (Or.inr rfl)⟩


/-! Generic list facts -/

lemma incPre_iff_take {w : ℕ} {L : List ℕ} : IncPre w L ↔ (L.take w).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    simp only [List.length_take] at hi hj
    simp only [List.getElem_take]
    exact h i j hij (by omega) (by omega)
  · intro h i j hij hj hjl
    have := h i j (by simp; omega) (by simp; omega) hij
    simpa using this

lemma incPre_mono {w w' : ℕ} {L : List ℕ} (hw : w' ≤ w) (h : IncPre w L) : IncPre w' L :=
  fun i j hij hj hjl => h i j hij (by omega) hjl

lemma incPre_block {Y R : List ℕ} {z y w : ℕ} (h : IncPre w (Y ++ z :: R)) (hy : y ∈ Y)
    (hzy : z < y) : w ≤ Y.length := by
  by_contra hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have := h i Y.length hi (by omega) (by simp)
  rw [List.getElem_append_left hi] at this
  simp at this
  omega

/-- values below `c` occur in increasing order -/
def LowInc (c : ℕ) (L : List ℕ) : Prop := (L.filter (· < c)).Pairwise (· < ·)

lemma filter_range_lt {k N : ℕ} (h : k ≤ N) : (List.range N).filter (· < k) = List.range k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro a ha
    simp at ha
    obtain ⟨b, _, rfl⟩ := ha
    simp
  · intro a ha
    simpa using ha

lemma filter_sorted_count {I : List ℕ} (h : I.Pairwise (· < ·)) {i : ℕ} (hi : i < I.length) :
    (I.filter (· < I[i])).length = i := by
  have hI := List.pairwise_iff_getElem.mp h
  have e : I.filter (· < I[i]) = (I.take i).filter (· < I[i]) ++ (I.drop i).filter (· < I[i]) := by
    rw [← List.filter_append, List.take_append_drop]
  rw [e, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp; omega
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
    simp only [List.length_drop] at hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp
    · exact le_of_lt (hI i (i + j) hi (by omega) (by omega))
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [List.length_take] at hj
    simp only [List.getElem_take, decide_eq_true_eq]
    exact hI j i (by omega) hi (by omega)

lemma sublist_filter_of_all {s L : List ℕ} {p : ℕ → Bool} (hs : s.Sublist L)
    (hp : ∀ x ∈ s, p x = true) : s.Sublist (L.filter p) := by
  have := hs.filter p
  rwa [List.filter_eq_self.mpr hp] at this

lemma perm_filter_lt {L : List ℕ} {k N : ℕ} (hL : L.Perm (List.range N)) (hk : k ≤ N) :
    (L.filter (· < k)).Perm (List.range k) := by
  have := hL.filter (· < k)
  rwa [filter_range_lt hk] at this


/-! Renumbering the skeleton -/

/-- renumber skeleton values: lows `i < l` go to `τ[i]`, the rest shift up by `k - l` -/
def fF (τ : List ℕ) (l k v : ℕ) : ℕ := if v < l then τ.getD v 0 else v + k - l

/-- inverse renumbering -/
def gF (τ : List ℕ) (l k v : ℕ) : ℕ :=
  if v < k then ((τ.take l).filter (· < v)).length else v + l - k

section renumber

variable {τ : List ℕ} {l k : ℕ} (hτ : ∀ x ∈ τ, x < k) (hl : l ≤ τ.length) (hinc : IncPre l τ)
include hτ hl hinc

lemma fF_strictMono : StrictMono (fF τ l k) := by
  intro a b hab
  unfold fF
  split_ifs with ha hb hb
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact hinc a b hab hb (by omega)
  · rw [List.getD_eq_getElem _ _ (by omega)]
    have := hτ _ (List.getElem_mem (show a < τ.length by omega))
    omega
  · omega
  · omega

omit hτ hl hinc in
lemma fF_l : fF τ l k l = k := by simp [fF]

lemma fF_lt_iff (v : ℕ) : fF τ l k v < k ↔ v < l := by
  have := (fF_strictMono hτ hl hinc).lt_iff_lt (a := v) (b := l)
  rwa [fF_l] at this

omit hτ hinc in
lemma map_fF_range : (List.range l).map (fF τ l k) = τ.take l := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [fF, h1, List.getElem?_eq_getElem (show i < τ.length by omega)]

lemma gF_fF {v : ℕ} : gF τ l k (fF τ l k v) = v := by
  by_cases hv : v < l
  · have hp : (τ.take l).Pairwise (· < ·) := incPre_iff_take.mp hinc
    have hvt : v < (τ.take l).length := by simp; omega
    have e1 : fF τ l k v = (τ.take l)[v] := by
      simp [fF, hv, List.getElem?_eq_getElem (show v < τ.length by omega)]
    have hk : fF τ l k v < k := (fF_lt_iff hτ hl hinc v).mpr hv
    rw [gF, if_pos hk, e1]
    exact filter_sorted_count hp hvt
  · have : ¬ fF τ l k v < k := fun h => hv ((fF_lt_iff hτ hl hinc v).mp h)
    rw [gF, if_neg this]
    simp only [fF, if_neg hv]
    omega

lemma fF_gF_low {v : ℕ} (hv : v ∈ τ.take l) : fF τ l k (gF τ l k v) = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hp : (τ.take l).Pairwise (· < ·) := incPre_iff_take.mp hinc
  have hk : (τ.take l)[i] < k := hτ _ (List.mem_of_mem_take (List.getElem_mem hi))
  rw [gF, if_pos hk, filter_sorted_count hp hi]
  simp only [List.length_take] at hi
  simp [fF, show i < l by omega, List.getElem?_eq_getElem (show i < τ.length by omega)]

omit hτ hl hinc in
lemma fF_gF_high {v : ℕ} (hv : k ≤ v) : fF τ l k (gF τ l k v) = v := by
  simp only [gF, show ¬ v < k by omega, if_false, fF, show ¬ v + l - k < l by omega]
  omega

end renumber


/-! The glued permutation avoids both patterns -/

lemma inC_glue {Y T I : List ℕ} {k : ℕ}
    (hτ : InC (I ++ T)) (hYk : InC (Y ++ [k])) (hYlow : Y.filter (· < k) = I)
    (hI : I.Pairwise (· < ·)) (hT : ∀ t ∈ T, t < k) (hYne : ∀ y ∈ Y, y ≠ k) :
    InC (Y ++ (T ++ [k])) := by
  have key : ∀ P, (P = P1 ∨ P = P2) → ¬ Occ P (I ++ T) → ¬ Occ P (Y ++ [k]) →
      ¬ Occ P (Y ++ (T ++ [k])) := by
    rintro P hP hPτ hPY ⟨s, hs, ho⟩
    obtain ⟨s1, r, rfl, h1, hr⟩ := List.sublist_append_iff.mp hs
    obtain ⟨s2, s3, rfl, h2, h3⟩ := List.sublist_append_iff.mp hr
    have hs1k : ∀ x ∈ s1, x ≠ k := fun x hx => hYne x (h1.subset hx)
    by_cases hhi : ∃ y ∈ s1, k < y
    · by_cases hs2 : s2 = []
      · subst hs2
        exact hPY ⟨s1 ++ s3, h1.append h3, by simpa using ho⟩
      · obtain ⟨y, hy, hky⟩ := hhi
        have hv : ∀ z ∈ s2 ++ s3, z < y := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · have := hT z (h2.subset hz); omega
          · have := List.sublist_singleton.mp h3
            rcases this with rfl | rfl
            · simp at hz
            · simp at hz; omega
        have hlen := maxPen hP ho hy hv
        simp only [List.length_append] at hlen
        have hl2 : s2.length = 1 := by
          have := List.length_pos_of_ne_nil hs2; omega
        have hl3 : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hl2
        subst hl3
        have htk : t < k := hT t (h2.subset (by simp))
        have hpw : (s1.filter (· < k)).Pairwise (· < ·) := by
          have := h1.filter (· < k)
          rw [hYlow] at this
          exact hI.sublist this
        have := swap_last hP (by simpa using ho) htk hs1k ⟨y, hy, hky⟩ hpw
        exact hPY ⟨s1 ++ [k], h1.append (List.Sublist.refl _), this⟩
    · simp only [not_exists, not_and, not_lt] at hhi
      have hs1lt : ∀ x ∈ s1, x < k := fun x hx =>
        lt_of_le_of_ne (hhi x hx) (hs1k x hx)
      rcases List.sublist_singleton.mp h3 with rfl | rfl
      · have hsub : s1.Sublist I := by
          rw [← hYlow]
          exact sublist_filter_of_all h1 (fun x hx => by simpa using hs1lt x hx)
        exact hPτ ⟨s1 ++ s2, hsub.append h2, by simpa using ho⟩
      · obtain ⟨b, hb, hkb⟩ := last_not_max hP (s := s1 ++ s2) (by simpa using ho)
        rcases List.mem_append.mp hb with hb | hb
        · have := hs1lt b hb; omega
        · have := hT b (h2.subset hb); omega
  exact ⟨key P1 (Or.inl rfl) hτ.1 hYk.1, key P2 (Or.inr rfl) hτ.2 hYk.2⟩


/-! Decomposition: non-run lows form a block just before the pivot -/

lemma decomp {q τ : List ℕ} {k l : ℕ} (hC : InC (q ++ [k])) (hkq : ∀ x ∈ q, x ≠ k)
    (hτ : q.filter (· < k) = τ) (hnd : τ.Nodup) (hl : l ≤ τ.length) (hinc : IncPre l τ)
    (hrun : ¬ (l + 1 ≤ τ.length ∧ IncPre (l + 1) τ)) :
    ∃ Y, q = Y ++ τ.drop l ∧ Y.filter (· < k) = τ.take l := by
  rcases Nat.eq_or_lt_of_le hl with hl' | hl'
  · refine ⟨q, ?_, ?_⟩
    · rw [hl', List.drop_length, List.append_nil]
    · rw [hl', List.take_length, hτ]
  have hni : ¬ IncPre (l + 1) τ := fun h => hrun ⟨hl', h⟩
  obtain ⟨i, hil, hbi⟩ : ∃ i, ∃ hil : i < l, τ[l] < τ[i] := by
    unfold IncPre at hni
    simp only [not_forall, not_lt] at hni
    obtain ⟨i, j, hij, hj, hjl, hle⟩ := hni
    have hjl' : j = l := by
      by_contra hne
      have := hinc i j hij (by omega) hjl
      omega
    subst hjl'
    refine ⟨i, hij, lt_of_le_of_ne hle ?_⟩
    intro heq
    have := (hnd.getElem_inj_iff).mp heq
    omega
  have memτ : ∀ x ∈ τ, x ∈ q ∧ x < k := by
    intro x hx
    rw [← hτ] at hx
    simpa using List.mem_filter.mp hx
  have hbmem : τ[l] ∈ q := (memτ _ (List.getElem_mem _)).1
  have hbk : τ[l] < k := (memτ _ (List.getElem_mem _)).2
  have hak : τ[i] < k := (memτ _ (List.getElem_mem _)).2
  obtain ⟨q1, q2, rfl⟩ := List.append_of_mem hbmem
  set b := τ[l] with hb
  set A := q1.filter (· < k) with hA
  set B := q2.filter (· < k) with hB
  have heq : τ = A ++ b :: B := by
    rw [← hτ, List.filter_append, List.filter_cons, if_pos (by simpa using hbk)]
  have hAl : A.length = l := by
    have e1 := List.getElem_of_eq heq (i := A.length) (by rw [heq]; simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero] at e1
    exact (hnd.getElem_inj_iff).mp e1
  have hai : τ[i] ∈ q1 := by
    have e1 := List.getElem_of_eq heq (i := i) (by omega)
    rw [List.getElem_append_left (by omega)] at e1
    rw [e1]
    exact List.mem_of_mem_filter (List.getElem_mem _)
  have hq2 : ∀ c ∈ q2, c < k := by
    intro c hc
    by_contra hck
    have hkc : k < c := lt_of_le_of_ne (not_lt.mp hck)
      (fun h => hkq c (by simp [hc]) h.symm)
    apply hC.1
    refine ⟨[τ[i], b, c, k], ?_, sameOrd_P1.mpr ⟨τ[i], b, c, k, rfl, hbi, hak, hkc⟩⟩
    have h1 : [τ[i]].Sublist q1 := List.singleton_sublist.mpr hai
    have h2 : [b, c].Sublist (b :: q2) := (List.singleton_sublist.mpr hc).cons_cons b
    have := (h1.append h2).append (List.Sublist.refl [k])
    simpa using this
  have hBq : B = q2 := List.filter_eq_self.mpr (fun a ha => by simpa using hq2 a ha)
  refine ⟨q1, ?_, ?_⟩
  · rw [heq, List.drop_left' hAl, hBq]
  · rw [heq, List.take_left' hAl]


/-! Facts about renumbering lists -/

lemma lowInc_map {f : ℕ → ℕ} (hf : StrictMono f) {l k : ℕ} (hfl : f l = k) {S : List ℕ} :
    LowInc k (S.map f) ↔ LowInc l S := by
  unfold LowInc
  rw [List.filter_map, List.pairwise_map]
  have e : ((fun x => decide (x < k)) ∘ f) = (fun x => decide (x < l)) := by
    funext _
    simp only [Function.comp, ← hfl, hf.lt_iff_lt]
  rw [e]
  constructor
  · intro h; exact h.imp (fun hab => hf.lt_iff_lt.mp hab)
  · intro h; exact h.imp (fun hab => hf hab)

lemma filter_low_eq_range {S : List ℕ} {l N : ℕ} (hS : S.Perm (List.range N)) (hlN : l ≤ N)
    (hlow : LowInc l S) : S.filter (· < l) = List.range l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hlow List.pairwise_lt_range
    (perm_filter_lt hS hlN)

lemma mem_range_perm {L : List ℕ} {N x : ℕ} (hL : L.Perm (List.range N)) :
    x ∈ L ↔ x < N := by
  rw [hL.mem_iff, List.mem_range]

lemma map_fF_range_full {τ : List ℕ} {l k m : ℕ} (hl : l ≤ τ.length) :
    (List.range (l + (1 + m))).map (fF τ l k) =
      τ.take l ++ (List.range (1 + m)).map (fun x => k + x) := by
  rw [List.range_add, List.map_append, map_fF_range hl, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, fF, show ¬ l + x < l by omega, if_false]
  omega


/-! Gluing -/

/-- glue a low permutation `τ` with run `l` and a skeleton `S0 ++ [l]` -/
def glue (k l : ℕ) (τ S : List ℕ) : List ℕ :=
  (S.dropLast).map (fF τ l k) ++ (τ.drop l ++ [k])

section glue

variable {τ S0 : List ℕ} {k l m : ℕ} (hτP : τ.Perm (List.range k)) (hl : l ≤ k)
  (hinc : IncPre l τ) (hSP : (S0 ++ [l]).Perm (List.range (l + 1 + m)))
  (hlow : LowInc l (S0 ++ [l]))

include hτP

omit hτP in
lemma glue_eq : glue k l τ (S0 ++ [l]) = S0.map (fF τ l k) ++ (τ.drop l ++ [k]) := by
  simp [glue]

lemma tau_lt : ∀ x ∈ τ, x < k := fun x hx => (mem_range_perm hτP).mp hx

lemma tau_len : τ.length = k := by simpa using hτP.length_eq

include hl hinc

lemma fF_mono' : StrictMono (fF τ l k) :=
  fF_strictMono (tau_lt hτP) (by rw [tau_len hτP]; exact hl) hinc

include hSP hlow

lemma filterY : (S0.map (fF τ l k)).filter (· < k) = τ.take l := by
  have hl' : l ≤ τ.length := by rw [tau_len hτP]; exact hl
  rw [List.filter_map]
  have e : ((fun x => decide (x < k)) ∘ fF τ l k) = (fun x => decide (x < l)) := by
    funext x
    simp [Function.comp, fF_lt_iff (tau_lt hτP) hl' hinc]
  rw [e]
  have h2 := filter_low_eq_range hSP (by omega) hlow
  rw [List.filter_append] at h2
  have h3 : [l].filter (· < l) = [] := by simp
  rw [h3, List.append_nil] at h2
  rw [h2, map_fF_range hl']

lemma glue_filter : (glue k l τ (S0 ++ [l])).filter (· < k) = τ := by
  rw [glue_eq, List.filter_append, List.filter_append, filterY hτP hl hinc hSP hlow,
    List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro a ha
    simp at ha
    simp [ha]
  · intro a ha
    simpa using tau_lt hτP a (List.mem_of_mem_drop ha)


omit hinc hlow in
open List in
lemma glue_perm : (glue k l τ (S0 ++ [l])).Perm (List.range (k + 1 + m)) := by
  have hl' : l ≤ τ.length := by rw [tau_len hτP]; exact hl
  have h1 : (S0 ++ [l]).map (fF τ l k) ~ (List.range (l + (1 + m))).map (fF τ l k) := by
    rw [show l + (1 + m) = l + 1 + m by omega]; exact hSP.map _
  rw [map_fF_range_full hl', List.map_append] at h1
  simp only [List.map_cons, List.map_nil, fF_l] at h1
  rw [glue_eq]
  calc S0.map (fF τ l k) ++ (τ.drop l ++ [k])
      ~ S0.map (fF τ l k) ++ ([k] ++ τ.drop l) := List.perm_append_comm.append_left _
    _ = (S0.map (fF τ l k) ++ [k]) ++ τ.drop l := by simp
    _ ~ (τ.take l ++ (List.range (1 + m)).map (fun x => k + x)) ++ τ.drop l := h1.append_right _
    _ ~ τ.take l ++ (τ.drop l ++ (List.range (1 + m)).map (fun x => k + x)) := by
        rw [List.append_assoc]; exact List.perm_append_comm.append_left _
    _ = τ ++ (List.range (1 + m)).map (fun x => k + x) := by
        rw [← List.append_assoc, List.take_append_drop]
    _ ~ List.range k ++ (List.range (1 + m)).map (fun x => k + x) := hτP.append_right _
    _ = List.range (k + 1 + m) := by rw [show k + 1 + m = k + (1 + m) by omega]; exact List.range_add.symm

lemma glue_inC (hτC : InC τ) (hSC : InC (S0 ++ [l])) : InC (glue k l τ (S0 ++ [l])) := by
  have hf := fF_mono' hτP hl hinc
  rw [glue_eq]
  have hnd : (S0 ++ [l]).Nodup := hSP.nodup_iff.mpr List.nodup_range
  refine inC_glue (I := τ.take l) ?_ ?_ (filterY hτP hl hinc hSP hlow) (incPre_iff_take.mp hinc)
    ?_ ?_
  · rwa [List.take_append_drop]
  · have := (inC_map hf).mpr hSC
    simpa [List.map_append, fF_l] using this
  · intro t ht
    exact tau_lt hτP t (List.mem_of_mem_drop ht)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    intro h
    have hvl : v = l := hf.injective (h.trans fF_l.symm)
    subst hvl
    have := List.nodup_append.mp hnd
    exact this.2.2 v hv v (by simp) rfl

omit hlow in
lemma glue_incPre (hm : 1 ≤ m) {w : ℕ} (hI : IncPre w (S0 ++ [l])) :
    w ≤ k + 1 + m ∧ IncPre w (glue k l τ (S0 ++ [l])) := by
  have hf := fF_mono' hτP hl hinc
  have hy : l + m ∈ S0 := by
    have : l + m ∈ S0 ++ [l] := (mem_range_perm hSP).mpr (by omega)
    rcases List.mem_append.mp this with h | h
    · exact h
    · simp at h; omega
  have hb := incPre_block (Y := S0) (R := []) hI hy (by omega)
  have hlen : S0.length = l + m := by
    have := hSP.length_eq; simp at this; omega
  refine ⟨by omega, ?_⟩
  rw [glue_eq]
  have h1 : IncPre w S0 := (incPre_append hb).mp hI
  have h2 : IncPre w (S0.map (fF τ l k)) := (incPre_map hf).mpr h1
  exact (incPre_append (by simpa using hb)).mpr h2

omit hτP hl hinc hSP hlow in
lemma glue_last : (glue k l τ (S0 ++ [l])).getLast? = some k := by
  rw [glue_eq, ← List.append_assoc]
  exact List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩

end glue


/-! The sets -/

open Classical in
/-- low permutations of size `k` with initial run exactly `l` -/
noncomputable def ts (k l : ℕ) : Finset (List ℕ) :=
  (Perms k).filter (fun τ => InC τ ∧ IncPre l τ ∧ ¬ (l + 1 ≤ k ∧ IncPre (l + 1) τ))

open Classical in
/-- skeletons -/
noncomputable def sk (l m w : ℕ) : Finset (List ℕ) :=
  (Perms (l + 1 + m)).filter (fun S => InC S ∧ S.getLast? = some l ∧ LowInc l S ∧
    w ≤ l + 1 + m ∧ IncPre w S)

open Classical in
/-- cores -/
noncomputable def us (l m w : ℕ) : Finset (List ℕ) :=
  (Perms (l + 1 + m)).filter (fun S => InC S ∧ S.getLast? = some l ∧ LowInc l S ∧
    (0 < l → S.head? ≠ some 0) ∧ w ≤ l + 1 + m ∧ IncPre w S)

open Classical in
/-- permutations ending with value `k`, below the maximum -/
noncomputable def aset (k m w : ℕ) : Finset (List ℕ) :=
  (Perms (k + 1 + m)).filter (fun p => InC p ∧ w ≤ k + 1 + m ∧ IncPre w p ∧ p.getLast? = some k)

lemma mem_ts {k l : ℕ} {τ : List ℕ} : τ ∈ ts k l ↔ τ.Perm (List.range k) ∧
    InC τ ∧ IncPre l τ ∧ ¬ (l + 1 ≤ k ∧ IncPre (l + 1) τ) := by
  simp [ts, mem_Perms]

lemma mem_sk {l m w : ℕ} {S : List ℕ} : S ∈ sk l m w ↔ S.Perm (List.range (l + 1 + m)) ∧
    InC S ∧ S.getLast? = some l ∧ LowInc l S ∧ w ≤ l + 1 + m ∧ IncPre w S := by
  simp [sk, mem_Perms]

lemma mem_us {l m w : ℕ} {S : List ℕ} : S ∈ us l m w ↔ S.Perm (List.range (l + 1 + m)) ∧
    InC S ∧ S.getLast? = some l ∧ LowInc l S ∧
    (0 < l → S.head? ≠ some 0) ∧ w ≤ l + 1 + m ∧ IncPre w S := by
  simp [us, mem_Perms]

lemma mem_aset {k m w : ℕ} {p : List ℕ} : p ∈ aset k m w ↔ p.Perm (List.range (k + 1 + m)) ∧
    InC p ∧ w ≤ k + 1 + m ∧ IncPre w p ∧ p.getLast? = some k := by
  simp [aset, mem_Perms]


/-! Every permutation ending below the maximum is glued -/

open Classical in
lemma glue_surj {k m w : ℕ} (hm : 1 ≤ m) {p : List ℕ} (hp : p ∈ aset k m w) :
    ∃ l τ S, l < k + 1 ∧ τ ∈ ts k l ∧ S ∈ sk l m w ∧ glue k l τ S = p := by
  obtain ⟨hpP, hC, hwle, hwI, hlast⟩ := mem_aset.mp hp
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have hnd : (q ++ [k]).Nodup := hpP.nodup_iff.mpr List.nodup_range
  have hkq : ∀ x ∈ q, x ≠ k := by
    intro x hx hxk
    subst hxk
    exact (List.nodup_append.mp hnd).2.2 x hx x (by simp) rfl
  set τ := q.filter (· < k) with hτdef
  have hτP : τ.Perm (List.range k) := by
    have := perm_filter_lt hpP (k := k) (by omega)
    rw [List.filter_append] at this
    have h3 : [k].filter (· < k) = [] := by simp
    rwa [h3, List.append_nil] at this
  have hτlen : τ.length = k := by simpa using hτP.length_eq
  have hτk : ∀ x ∈ τ, x < k := fun x hx => (mem_range_perm hτP).mp hx
  set l := Nat.findGreatest (fun l => IncPre l τ) k with hldef
  have hinc : IncPre l τ :=
    Nat.findGreatest_spec (P := fun l => IncPre l τ) (m := 0) (Nat.zero_le k) (incPre_zero τ)
  have hlk : l ≤ k := Nat.findGreatest_le k
  have hrun : ¬ (l + 1 ≤ k ∧ IncPre (l + 1) τ) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self l) h.1 h.2
  have hl' : l ≤ τ.length := by omega
  obtain ⟨Y, hq, hY⟩ := decomp hC hkq rfl (hτP.nodup_iff.mpr List.nodup_range) hl' hinc
    (by rwa [hτlen])
  rw [← hτdef] at hq hY
  have hf : StrictMono (fF τ l k) := fF_strictMono hτk hl' hinc
  have hYfg : (Y.map (gF τ l k)).map (fF τ l k) = Y := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Y]
    apply List.map_congr_left
    intro v hv
    by_cases hvk : v < k
    · have : v ∈ τ.take l := by
        rw [← hY]; exact List.mem_filter.mpr ⟨hv, by simpa using hvk⟩
      exact fF_gF_low hτk hl' hinc this
    · exact fF_gF_high (by omega)
  set S := Y.map (gF τ l k) ++ [l] with hSdef
  have hmapS : S.map (fF τ l k) = Y ++ [k] := by
    rw [hSdef, List.map_append, hYfg]; simp [fF_l]
  have hsub : (Y ++ [k]).Sublist (q ++ [k]) := by
    rw [hq]
    exact (List.sublist_append_left Y _).append (List.Sublist.refl _)
  have hqlen : q.length = k + m := by
    have := hpP.length_eq; simp at this; omega
  have hYlen : Y.length = l + m := by
    have := congrArg List.length hq
    simp [hτlen] at this
    omega
  have hhigh : k + m ∈ Y := by
    have h1 : k + m ∈ q ++ [k] := (mem_range_perm hpP).mpr (by omega)
    rw [hq] at h1
    simp only [List.mem_append, List.mem_singleton] at h1
    rcases h1 with (h1 | h1) | h1
    · exact h1
    · have := hτk _ (List.mem_of_mem_drop h1); omega
    · omega
  have hwY : w ≤ Y.length := by
    obtain ⟨z, R, hzR⟩ := List.exists_cons_of_ne_nil
      (show τ.drop l ++ [k] ≠ [] by simp)
    have hz : z ≤ k := by
      have : z ∈ τ.drop l ++ [k] := by rw [hzR]; simp
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · have := hτk _ (List.mem_of_mem_drop h); omega
      · omega
    have hI : IncPre w (Y ++ z :: R) := by
      rw [← hzR, ← List.append_assoc, ← hq]; exact hwI
    exact incPre_block hI hhigh (by omega)
  refine ⟨l, τ, S, by omega, mem_ts.mpr ⟨hτP, ?_, hinc, hrun⟩, mem_sk.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact inC_of_sublist ((List.filter_sublist).trans (List.sublist_append_left q [k])) hC
  · rw [perm_range_iff]
    refine ⟨by simp [hSdef, hYlen]; omega, ?_, ?_⟩
    · apply List.Nodup.of_map (fF τ l k)
      rw [hmapS]
      exact hnd.sublist hsub
    · intro x hx
      have h1 : fF τ l k x ∈ q ++ [k] := hsub.subset (hmapS ▸ List.mem_map_of_mem hx)
      have h2 := (mem_range_perm hpP).mp h1
      unfold fF at h2
      split_ifs at h2 with hxl
      · omega
      · omega
  · rw [← inC_map hf, hmapS]
    exact inC_of_sublist hsub hC
  · simp [hSdef]
  · rw [← lowInc_map hf fF_l, hmapS]
    unfold LowInc
    rw [List.filter_append, hY]
    have h3 : [k].filter (· < k) = [] := by simp
    rw [h3, List.append_nil]
    exact incPre_iff_take.mp hinc
  · omega
  · rw [← incPre_map hf, hmapS, incPre_append (by omega)]
    rw [hq, List.append_assoc, incPre_append hwY] at hwI
    exact hwI
  · rw [hSdef, glue_eq, hYfg, hq]
    simp


/-! Counting step A -/

lemma run_unique {k l l' : ℕ} {τ : List ℕ} (hl : l ≤ k) (hl' : l' ≤ k)
    (h1 : IncPre l τ) (h2 : ¬ (l + 1 ≤ k ∧ IncPre (l + 1) τ))
    (h1' : IncPre l' τ) (h2' : ¬ (l' + 1 ≤ k ∧ IncPre (l' + 1) τ)) : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · exact absurd ⟨by omega, incPre_mono (by omega) h1'⟩ h2
  · exact h
  · exact absurd ⟨by omega, incPre_mono (by omega) h1⟩ h2'

lemma card_aset {k m w : ℕ} (hm : 1 ≤ m) :
    (aset k m w).card = ∑ l ∈ Finset.range (k + 1), (ts k l).card * (sk l m w).card := by
  simp_rw [← Finset.card_product]
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun x _ => glue k x.1 x.2.1 x.2.2)
  · rintro ⟨l, τ, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
    obtain ⟨hlk, hτ, hS⟩ := hx
    obtain ⟨hτP, hτC, hinc, -⟩ := mem_ts.mp hτ
    obtain ⟨hSP, hSC, hSl, hlow, hw, hwI⟩ := mem_sk.mp hS
    obtain ⟨S0, rfl⟩ := List.getLast?_eq_some_iff.mp hSl
    have hl : l ≤ k := by omega
    obtain ⟨hw', hwI'⟩ := glue_incPre hτP hl hinc hSP hm hwI
    exact mem_aset.mpr ⟨glue_perm hτP hl hSP, glue_inC hτP hl hinc hSP hlow hτC hSC, hw', hwI',
      glue_last⟩
  · rintro ⟨l, τ, S⟩ hx ⟨l', τ', S'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx hx'
    obtain ⟨hlk, hτ, hS⟩ := hx
    obtain ⟨hlk', hτ', hS'⟩ := hx'
    obtain ⟨hτP, hτC, hinc, hrun⟩ := mem_ts.mp hτ
    obtain ⟨hτP', hτC', hinc', hrun'⟩ := mem_ts.mp hτ'
    obtain ⟨hSP, hSC, hSl, hlow, hw, hwI⟩ := mem_sk.mp hS
    obtain ⟨hSP', hSC', hSl', hlow', hw', hwI'⟩ := mem_sk.mp hS'
    obtain ⟨S0, rfl⟩ := List.getLast?_eq_some_iff.mp hSl
    obtain ⟨S0', rfl⟩ := List.getLast?_eq_some_iff.mp hSl'
    simp only at heq
    have hττ : τ = τ' := by
      have e1 := glue_filter hτP (by omega) hinc hSP hlow
      have e2 := glue_filter hτP' (by omega) hinc' hSP' hlow'
      rw [← e1, ← e2, heq]
    subst hττ
    have hll : l = l' := run_unique (by omega) (by omega) hinc hrun hinc' hrun'
    subst hll
    rw [glue_eq, glue_eq] at heq
    have h1 := List.append_cancel_right heq
    have hf := fF_mono' hτP (by omega) hinc
    have h2 : S0 = S0' := (List.map_injective_iff.mpr hf.injective) h1
    subst h2
    rfl
  · intro p hp
    obtain ⟨l, τ, S, hl, hτ, hS, rfl⟩ := glue_surj hm hp
    exact ⟨⟨l, τ, S⟩, by simp [hl, hτ, hS], rfl⟩


/-! Counting step B: stripping initial minima -/

/-- prepend a new minimum -/
def cons0 (S : List ℕ) : List ℕ := 0 :: S.map Nat.succ

lemma succ_strictMono : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h

lemma cons0_perm {S : List ℕ} {N : ℕ} :
    (cons0 S).Perm (List.range (N + 1)) ↔ S.Perm (List.range N) := by
  rw [cons0, List.range_succ_eq_map, List.perm_cons]
  constructor
  · intro h
    have := h.map Nat.pred
    have e : (Nat.pred ∘ Nat.succ) = id := funext fun _ => rfl
    simpa [List.map_map, e] using this
  · intro h
    exact h.map _

lemma cons0_mem {l m w : ℕ} {S : List ℕ} : cons0 S ∈ sk (l + 1) m w ↔ S ∈ sk l m (w - 1) := by
  rw [mem_sk, mem_sk, show l + 1 + 1 + m = (l + 1 + m) + 1 by omega, cons0_perm]
  have hmin : ∀ a ∈ S.map Nat.succ, 0 < a := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.succ_pos b
  have hC : InC (cons0 S) ↔ InC S := by
    rw [cons0, inC_cons_iff hmin, inC_map succ_strictMono]
  have hL : (cons0 S).getLast? = some (l + 1) ↔ S.getLast? = some l := by
    rw [cons0, List.getLast?_cons, List.getLast?_map]
    cases h : S.getLast? <;> simp
  have hLow : LowInc (l + 1) (cons0 S) ↔ LowInc l S := by
    unfold LowInc cons0
    rw [List.filter_cons_of_pos (by simp), List.pairwise_cons, List.filter_map, List.pairwise_map]
    have e : ((fun x => decide (x < l + 1)) ∘ Nat.succ) = (fun x => decide (x < l)) := by
      funext x; simp [Function.comp]
    rw [e]
    simp only [Nat.succ_lt_succ_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun a ha => ?_, h⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos b
  have hI : IncPre w (cons0 S) ↔ IncPre (w - 1) S := by
    rcases w with _ | w
    · exact iff_of_true (incPre_zero _) (incPre_zero _)
    · rw [cons0, incPre_cons_min hmin, incPre_map succ_strictMono]
      simp
  rw [hC, hL, hLow, hI]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, by omega, f⟩
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, by omega, f⟩

open Classical in
lemma card_sk_succ (l m w : ℕ) :
    (sk (l + 1) m w).card = (us (l + 1) m w).card + (sk l m (w - 1)).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun S => S.head? = some 0), add_comm]
  congr 1
  · congr 1
    ext S
    rw [Finset.mem_filter, mem_sk, mem_us]
    constructor
    · rintro ⟨⟨a, b, c, d, e, f⟩, g⟩
      exact ⟨a, b, c, d, fun _ => g, e, f⟩
    · rintro ⟨a, b, c, d, g, e, f⟩
      exact ⟨⟨a, b, c, d, e, f⟩, g (Nat.succ_pos l)⟩
  · have himg : (sk (l + 1) m w).filter (fun S => S.head? = some 0) =
        (sk l m (w - 1)).image cons0 := by
      ext S
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hS, hh⟩
        obtain ⟨R, rfl⟩ : ∃ R, S = 0 :: R := by
          cases S with
          | nil => simp at hh
          | cons a R => simp at hh; exact ⟨R, by rw [hh]⟩
        have hP := (mem_sk.mp hS).1
        have hnd : (0 :: R).Nodup := hP.nodup_iff.mpr List.nodup_range
        have hR : ∀ x ∈ R, 0 < x := by
          intro x hx
          rcases Nat.eq_zero_or_pos x with h | h
          · subst h; exact absurd hx (List.nodup_cons.mp hnd).1
          · exact h
        have hRe : R = (R.map Nat.pred).map Nat.succ := by
          rw [List.map_map]
          conv_lhs => rw [← List.map_id R]
          apply List.map_congr_left
          intro x hx
          have := hR x hx
          simp [Function.comp]; omega
        refine ⟨R.map Nat.pred, ?_, ?_⟩
        · rw [← cons0_mem, cons0, ← hRe]; exact hS
        · rw [cons0, ← hRe]
      · rintro ⟨S', hS', rfl⟩
        exact ⟨cons0_mem.mpr hS', by simp [cons0]⟩
    rw [himg, Finset.card_image_of_injective]
    intro a b h
    simp only [cons0, List.cons.injEq, true_and] at h
    exact (List.map_injective_iff.mpr Nat.succ_injective) h

lemma card_sk (l m w : ℕ) :
    (sk l m w).card = ∑ j ∈ Finset.range (l + 1), (us (l - j) m (w - j)).card := by
  induction l generalizing w with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    congr 1
    ext S
    rw [mem_sk, mem_us]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, fun h => absurd h (lt_irrefl 0), e, f⟩
    · rintro ⟨a, b, c, d, -, e, f⟩; exact ⟨a, b, c, d, e, f⟩
  | succ l ih =>
    rw [card_sk_succ, ih, Finset.sum_range_succ' (fun j => (us (l + 1 - j) m (w - j)).card),
      add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show w - (j + 1) = w - 1 - j by omega, show l + 1 - (j + 1) = l - j by omega]


/-! Translating the permutation conditions -/

lemma incPre_L {n w : ℕ} (p : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, i < j → j.val < w → p i < p j) ↔ IncPre w (L p) := by
  constructor
  · intro h i j hij hj hjl
    rw [L_length] at hjl
    rw [L_getElem, L_getElem]
    exact h ⟨i, by omega⟩ ⟨j, hjl⟩ hij hj
  · intro h i j hij hj
    have := h i.1 j.1 hij hj (by rw [L_length]; exact j.2)
    rw [L_getElem, L_getElem] at this
    exact this

lemma avoids_P1 {n : ℕ} (p : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ↔ ¬ Occ P1 (L p) := by
  rw [avoids_iff]; rfl

lemma avoids_P2 {n : ℕ} (p : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ↔ ¬ Occ P2 (L p) := by
  rw [avoids_iff]; rfl

lemma last_L {l m : ℕ} (p : Equiv.Perm (Fin (l + 1 + m))) :
    (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ↔ (L p).getLast? = some l := by
  rw [List.getLast?_eq_getElem?, L_length, show l + 1 + m - 1 = l + m by omega,
    List.getElem?_eq_getElem (by rw [L_length]; omega), L_getElem, Option.some.injEq]
  constructor
  · intro h; exact h _ rfl
  · intro h i hi
    have : i = ⟨l + m, by omega⟩ := Fin.ext hi
    rw [this]
    exact h

lemma lowInc_L {N l : ℕ} (p : Equiv.Perm (Fin N)) :
    (∀ i j : Fin N, i < j → (p i).val < l → (p j).val < l → p i < p j) ↔ LowInc l (L p) := by
  unfold LowInc
  rw [List.pairwise_filter, List.pairwise_iff_getElem]
  simp only [decide_eq_true_eq]
  constructor
  · intro h i j hi hj hij h1 h2
    rw [L_getElem] at h1 h2 ⊢
    rw [L_getElem]
    exact h ⟨i, by rw [L_length] at hi; exact hi⟩ ⟨j, by rw [L_length] at hj; exact hj⟩ hij h1 h2
  · intro h i j hij h1 h2
    have := h i.1 j.1 (by rw [L_length]; exact i.2) (by rw [L_length]; exact j.2) hij
    simp only [L_getElem] at this
    exact this h1 h2

lemma head_L {N l : ℕ} (hN : 0 < N) (p : Equiv.Perm (Fin N)) :
    (0 < l → ∀ i : Fin N, i.val = 0 → (p i).val ≠ 0) ↔ (0 < l → (L p).head? ≠ some 0) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [L_length]; exact hN), L_getElem,
    ne_eq, Option.some.injEq]
  constructor
  · intro h hl; exact h hl _ rfl
  · intro h hl i hi
    have : i = ⟨0, hN⟩ := Fin.ext hi
    subst this
    exact h hl

open Classical in
/-- list version of `h` -/
noncomputable def hs (n w : ℕ) : Finset (List ℕ) :=
  (Perms n).filter (fun L => InC L ∧ w ≤ n ∧ IncPre w L)

open Classical in
lemma h_card (n w : ℕ) : Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} = (hs n w).card := by
  rw [hs, ← card_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  rw [avoids_P1, avoids_P2, incPre_L]
  unfold InC
  tauto

open Classical in
lemma u_card (l m w : ℕ) : Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} =
      (us l m w).card := by
  rw [us, ← card_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  rw [avoids_P1, avoids_P2, incPre_L, last_L, lowInc_L, head_L (by omega)]
  unfold InC
  tauto


/-! Assembling the recursion -/

open Classical in
lemma card_ts {k l : ℕ} (hl : l ≤ k) :
    ((ts k l).card : ℤ) = (hs k l).card - (hs k (l + 1)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := hs k l)
    (fun τ => l + 1 ≤ k ∧ IncPre (l + 1) τ)
  have e1 : (hs k l).filter (fun τ => l + 1 ≤ k ∧ IncPre (l + 1) τ) = hs k (l + 1) := by
    ext τ
    simp only [hs, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, b, c, d⟩, e, f⟩; exact ⟨a, b, e, f⟩
    · rintro ⟨a, b, e, f⟩; exact ⟨⟨a, b, hl, incPre_mono (by omega) f⟩, e, f⟩
  have e2 : (hs k l).filter (fun τ => ¬ (l + 1 ≤ k ∧ IncPre (l + 1) τ)) = ts k l := by
    ext τ
    simp only [hs, ts, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, b, c, d⟩, e⟩; exact ⟨a, b, d, e⟩
    · rintro ⟨a, b, d, e⟩; exact ⟨⟨a, b, hl, d⟩, e⟩
  rw [e1, e2] at hsplit
  omega

lemma mem_of_getLast? {p : List ℕ} {x : ℕ} (h : p.getLast? = some x) : x ∈ p := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

open Classical in
lemma card_hs_split (n w : ℕ) : (hs (n + 1) w).card = ∑ k ∈ Finset.range (n + 1),
    ((hs (n + 1) w).filter (fun p => p.getLast? = some k)).card := by
  have hne : ∀ p ∈ hs (n + 1) w, ∃ x, p.getLast? = some x := by
    intro p hp
    have hP := mem_Perms.mp (Finset.mem_filter.mp hp).1
    cases h : p.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      subst h
      have := hP.length_eq
      simp at this
    | some x => exact ⟨x, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.getLast?.getD 0)
    (t := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.filter_congr
    intro p hp
    obtain ⟨x, hx⟩ := hne p hp
    simp [hx]
  · intro p hp
    obtain ⟨x, hx⟩ := hne p hp
    have hP := mem_Perms.mp (Finset.mem_filter.mp hp).1
    simp only [hx, Option.getD_some, Finset.coe_range, Set.mem_Iio]
    exact (mem_range_perm hP).mp (mem_of_getLast? hx)

open Classical in
lemma fiber_lt {n k w : ℕ} (hk : k < n) :
    (hs (n + 1) w).filter (fun p => p.getLast? = some k) = aset k (n - k) w := by
  ext p
  rw [Finset.mem_filter, hs, Finset.mem_filter, mem_aset, mem_Perms,
    show k + 1 + (n - k) = n + 1 by omega]
  tauto

open Classical in
lemma fiber_max (n w : ℕ) :
    ((hs (n + 1) w).filter (fun p => p.getLast? = some n)).card =
      if w = n + 1 then 1 else (hs n w).card := by
  have himg : (hs (n + 1) w).filter (fun p => p.getLast? = some n) =
      ((Perms n).filter (fun q => InC (q ++ [n]) ∧ w ≤ n + 1 ∧ IncPre w (q ++ [n]))).image
        (fun q => q ++ [n]) := by
    ext p
    rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨hP, hR⟩, hl⟩
      obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      refine ⟨q, Finset.mem_filter.mpr ⟨?_, hR⟩, rfl⟩
      rw [mem_Perms] at hP ⊢
      rwa [List.range_succ, List.perm_append_right_iff] at hP
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hP, hR⟩ := Finset.mem_filter.mp hq
      refine ⟨⟨?_, hR⟩, List.getLast?_eq_some_iff.mpr ⟨q, rfl⟩⟩
      rw [mem_Perms] at hP ⊢
      rwa [List.range_succ, List.perm_append_right_iff]
  rw [himg, Finset.card_image_of_injective _ (List.append_left_injective [n])]
  have hlt : ∀ q ∈ Perms n, ∀ a ∈ q, a < n := fun q hq a ha =>
    (mem_range_perm (mem_Perms.mp hq)).mp ha
  split_ifs with hw
  · subst hw
    rw [Finset.card_eq_one]
    refine ⟨List.range n, ?_⟩
    ext q
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, -, -, hI⟩
      have hP := mem_Perms.mp hq
      have hlen : q.length = n := by simpa using hP.length_eq
      have h1 : IncPre n q := (incPre_append (by omega)).mp (incPre_mono (by omega) hI)
      have h2 : q.Pairwise (· < ·) := by
        have := incPre_iff_take.mp h1
        rwa [List.take_of_length_le (by omega)] at this
      exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) h2
        List.pairwise_lt_range hP
    · rintro rfl
      refine ⟨mem_Perms.mpr (List.Perm.refl _), ?_, le_refl _, ?_⟩
      · rw [← List.range_succ]; exact inC_range _
      · rw [← List.range_succ, incPre_iff_take]
        exact List.pairwise_lt_range.sublist (List.take_sublist _ _)
  · congr 1
    apply Finset.filter_congr
    intro q hq
    rw [inC_append_max (hlt q hq)]
    have hlen : q.length = n := by simpa using (mem_Perms.mp hq).length_eq
    constructor
    · rintro ⟨a, b, c⟩
      have hwn : w ≤ n := by omega
      exact ⟨a, hwn, (incPre_append (by omega)).mp c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, by omega, (incPre_append (by omega)).mpr c⟩

end A022558H1

open A022558H1 in
theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H1 := by
  intro h u hh hu n w
  have hH : ∀ n w, h n w = ((hs n w).card : ℤ) := fun n w => by rw [hh, h_card]
  have hU : ∀ l m w, u l m w = ((us l m w).card : ℤ) := fun l m w => by rw [hu, u_card]
  simp only [hH, hU]
  rw [card_hs_split, Finset.sum_range_succ, fiber_max]
  push_cast
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [fiber_lt hk, card_aset (by omega)]
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  rw [card_ts (by omega), card_sk]
  push_cast
  rfl
