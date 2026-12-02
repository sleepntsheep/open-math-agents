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

/-! Proof of `OMA.R_oeis_a022558_R1_H2_R1.H2`: the values `u 0` and `u 1`. -/

namespace A022558H2

open A022558C OMA.S_oeis_a022558 Classical

/-! ### From permutations to lists -/

lemma inC_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3]) ↔ InC (L p) := by
  rw [avoids_iff, avoids_iff]
  rfl

lemma incPre_iff {n w : ℕ} (p : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, i < j → j.val < w → p i < p j) ↔ IncPre w (L p) := by
  have hn := L_length p
  constructor
  · intro h i j hij hj hjl
    rw [L_getElem, L_getElem]
    exact h ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.mk_lt_mk.mpr hij) hj
  · intro h i j hij hj
    have := h i.1 j.1 hij hj (by rw [hn]; exact j.2)
    rw [L_getElem, L_getElem] at this
    exact this

/-- list form of the conditions defining `h n w` -/
def HP (n w : ℕ) (l : List ℕ) : Prop := InC l ∧ w ≤ n ∧ IncPre w l

/-- list form of the conditions defining `u a m w` -/
def UP (a m w : ℕ) (l : List ℕ) : Prop :=
  InC l ∧ (∀ i (hi : i < l.length), i = a + m → l[i] = a) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < a → l[j] < a → l[i] < l[j]) ∧
    (0 < a → ∀ i (hi : i < l.length), i = 0 → l[i] ≠ 0) ∧ w ≤ a + 1 + m ∧ IncPre w l

lemma h_card (n w : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} =
      ((Perms n).filter (HP n w)).card := by
  rw [← card_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  rw [HP, ← inC_iff, ← incPre_iff]
  tauto

lemma u_card (a m w : ℕ) :
    Nat.card {p : Equiv.Perm (Fin (a + 1 + m)) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (a + 1 + m), i.val = a + m → (p i).val = a) ∧
          (∀ i j : Fin (a + 1 + m), i < j → (p i).val < a → (p j).val < a → p i < p j) ∧
          (0 < a → ∀ i : Fin (a + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ a + 1 + m ∧ ∀ i j : Fin (a + 1 + m), i < j → j.val < w → p i < p j} =
      ((Perms (a + 1 + m)).filter (UP a m w)).card := by
  rw [← card_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  have hn := L_length p
  have e1 : (∀ i : Fin (a + 1 + m), i.val = a + m → (p i).val = a) ↔
      (∀ i (hi : i < (L p).length), i = a + m → (L p)[i] = a) := by
    constructor
    · intro h i hi hia
      rw [L_getElem]
      exact h _ hia
    · intro h i hia
      have := h i.1 (by omega) hia
      rwa [L_getElem] at this
  have e2 : (∀ i j : Fin (a + 1 + m), i < j → (p i).val < a → (p j).val < a → p i < p j) ↔
      (∀ i j (hi : i < (L p).length) (hj : j < (L p).length), i < j → (L p)[i] < a →
        (L p)[j] < a → (L p)[i] < (L p)[j]) := by
    constructor
    · intro h i j hi hj hij hia hja
      rw [L_getElem] at hia ⊢
      rw [L_getElem] at hja ⊢
      exact h _ _ (Fin.mk_lt_mk.mpr hij) hia hja
    · intro h i j hij hia hja
      have := h i.1 j.1 (by omega) (by omega) hij (by rw [L_getElem]; exact hia)
        (by rw [L_getElem]; exact hja)
      rw [L_getElem, L_getElem] at this
      exact this
  have e3 : (0 < a → ∀ i : Fin (a + 1 + m), i.val = 0 → (p i).val ≠ 0) ↔
      (0 < a → ∀ i (hi : i < (L p).length), i = 0 → (L p)[i] ≠ 0) := by
    constructor
    · intro h ha i hi hi0
      rw [L_getElem]
      exact h ha _ hi0
    · intro h ha i hi0
      have := h ha i.1 (by omega) hi0
      rwa [L_getElem] at this
  rw [UP, ← inC_iff, ← incPre_iff, ← e1, ← e2, ← e3]
  tauto

/-! ### Building permutations of `range n` -/

lemma perm_of {l : List ℕ} {n : ℕ} (hlen : l.length = n) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l ∈ Perms n := mem_Perms.mpr ((perm_range_iff l).mpr ⟨hlen, hnd, hlt⟩)

lemma of_perm {l : List ℕ} {n : ℕ} (h : l ∈ Perms n) :
    l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n := (perm_range_iff l).mp (mem_Perms.mp h)

/-! ### `u 0 m w = h m w` -/

lemma smono_succ : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h

lemma inC_append_zero (q : List ℕ) : InC (q.map Nat.succ ++ [0]) ↔ InC q := by
  rw [inC_append_iff (by rintro ⟨a, _, b, _, _, hb⟩; omega), inC_map smono_succ]

lemma decomp_last {l : List ℕ} (hne : l ≠ []) :
    l = l.dropLast ++ [l[l.length - 1]'(by
      have := List.length_pos_iff.mpr hne; omega)] := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.getLast_eq_getElem]

lemma u0_eq (m w : ℕ) (hm : 1 ≤ m) :
    ((Perms (0 + 1 + m)).filter (UP 0 m w)).card = ((Perms m).filter (HP m w)).card := by
  symm
  apply Finset.card_nbij' (fun q => q.map Nat.succ ++ [0]) (fun l => l.dropLast.map Nat.pred)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    obtain ⟨hp, hC, hw, hinc⟩ := hq
    obtain ⟨hlen, hnd, hlt⟩ := of_perm hp
    refine ⟨perm_of (by simp; omega) ?_ ?_, (inC_append_zero q).mpr hC, ?_, ?_, ?_, by omega, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.map Nat.succ_injective, List.nodup_singleton 0, ?_⟩
      intro a ha b hb
      simp at ha hb
      omega
    · intro x hx
      simp at hx
      rcases hx with ⟨y, hy, rfl⟩ | rfl
      · have := hlt y hy; omega
      · omega
    · intro i hi hi'
      subst hi'
      simp [List.getElem_append_right, hlen]
    · intro i j hi hj _ hia
      omega
    · intro h
      omega
    · rw [incPre_append (by simp; omega), incPre_map smono_succ]
      exact hinc
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
    obtain ⟨hp, hC, hlast, _, _, hw, hinc⟩ := hl
    obtain ⟨hlen, hnd, hlt⟩ := of_perm hp
    have hne : l ≠ [] := by
      intro h; subst h; simp at hlen; omega
    have hl0 : l[l.length - 1]'(by omega) = 0 := hlast _ _ (by omega)
    have hdec := decomp_last hne
    rw [hl0] at hdec
    set d := l.dropLast with hd
    have hdpos : ∀ x ∈ d, 0 < x := by
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | h
      · rw [hdec] at hnd
        rw [List.nodup_append] at hnd
        exact absurd (hnd.2.2 0 hx 0 (by simp)) (by simp)
      · exact h
    have hmap : (d.map Nat.pred).map Nat.succ = d := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id d]
      apply List.map_congr_left
      intro x hx
      have := hdpos x hx
      simp; omega
    have hl' : l = (d.map Nat.pred).map Nat.succ ++ [0] := by rw [hmap]; exact hdec
    have hdlen : d.length = m := by
      have := congrArg List.length hdec; simp at this; omega
    rw [hl'] at hC hinc
    refine ⟨perm_of (by simp [hdlen]) ?_ ?_, (inC_append_zero _).mp hC, ?_, ?_⟩
    · rw [hdec, List.nodup_append] at hnd
      refine hnd.1.map_on ?_
      intro x hx y hy hxy
      have := hdpos x hx; have := hdpos y hy; simp at hxy; omega
    · intro x hx
      simp at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have h1 : y ∈ l := by rw [hdec]; simp [hy]
      have := hlt y h1
      have := hdpos y hy
      omega
    · by_contra hwm
      have hwm' : w = m + 1 := by omega
      have := hinc (m - 1) m (by omega) (by omega) (by simp; omega)
      simp [List.getElem_append_right, hdlen] at this
    · have hwm : w ≤ m := by
        by_contra hwm
        have hwm' : w = m + 1 := by omega
        have := hinc (m - 1) m (by omega) (by omega) (by simp; omega)
        simp [List.getElem_append_right, hdlen] at this
      rw [incPre_append (by simp; omega), incPre_map smono_succ] at hinc
      exact hinc
  · intro q _
    simp [List.map_map, Function.comp_def]
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl
    obtain ⟨hp, _, hlast, _⟩ := hl
    obtain ⟨hlen, hnd, _⟩ := of_perm hp
    have hne : l ≠ [] := by
      intro h; subst h; simp at hlen; omega
    have hl0 : l[l.length - 1]'(by omega) = 0 := hlast _ _ (by omega)
    have hdec := decomp_last hne
    rw [hl0] at hdec
    have hdpos : ∀ x ∈ l.dropLast, 0 < x := by
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | h
      · rw [hdec, List.nodup_append] at hnd
        exact absurd (hnd.2.2 0 hx 0 (by simp)) (by simp)
      · exact h
    simp only
    conv_rhs => rw [hdec]
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.dropLast]
    apply List.map_congr_left
    intro x hx
    have := hdpos x hx
    simp; omega

/-! ### `u 1 m w = h (m + 1) w - h m (w - 1)` -/

lemma map_pred_succ {d : List ℕ} (h : ∀ x ∈ d, 0 < x) : (d.map Nat.pred).map Nat.succ = d := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id d]
  apply List.map_congr_left
  intro x hx
  have := h x hx
  simp; omega

lemma head0_eq (m w : ℕ) :
    (((Perms (m + 1)).filter (HP (m + 1) w)).filter (fun l => l.head? = some 0)).card =
      ((Perms m).filter (HP m (w - 1))).card := by
  rw [Finset.filter_filter]
  symm
  apply Finset.card_nbij' (fun q => 0 :: q.map Nat.succ) (fun l => l.tail.map Nat.pred)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    obtain ⟨hp, hC, hw, hinc⟩ := hq
    obtain ⟨hlen, hnd, hlt⟩ := of_perm hp
    have hpos : ∀ a ∈ q.map Nat.succ, 0 < a := by intro a ha; simp at ha; omega
    refine ⟨perm_of (by simp [hlen]) ?_ ?_, ⟨?_, by omega, ?_⟩, by simp⟩
    · refine List.nodup_cons.mpr ⟨by simp, hnd.map Nat.succ_injective⟩
    · intro x hx
      simp at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · omega
      · have := hlt y hy; omega
    · rw [inC_cons_iff hpos, inC_map smono_succ]; exact hC
    · rcases w with _ | w
      · exact incPre_zero _
      · rw [incPre_cons_min hpos, incPre_map smono_succ]; simpa using hinc
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
    obtain ⟨hp, ⟨hC, hw, hinc⟩, h0⟩ := hl
    obtain ⟨hlen, hnd, hlt⟩ := of_perm hp
    rcases l with _ | ⟨a, t⟩
    · simp at h0
    simp at h0
    subst h0
    have htpos : ∀ x ∈ t, 0 < x := by
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | h
      · exact absurd hx (List.nodup_cons.mp hnd).1
      · exact h
    have ht := map_pred_succ htpos
    simp only [List.tail_cons]
    rw [← ht] at hC hinc hnd
    refine ⟨perm_of (by simp at hlen ⊢; omega) ?_ ?_, ?_, by omega, ?_⟩
    · have := (List.nodup_cons.mp hnd).2
      exact List.Nodup.of_map _ this
    · intro x hx
      simp at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hlt y (by simp [hy])
      have := htpos y hy
      omega
    · rwa [inC_cons_iff (by intro a ha; simp at ha; omega), inC_map smono_succ] at hC
    · rcases w with _ | w
      · exact incPre_zero _
      · rwa [incPre_cons_min (by intro a ha; simp at ha; omega), incPre_map smono_succ] at hinc
  · intro q _
    simp [List.map_map, Function.comp_def]
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl
    obtain ⟨hp, _, h0⟩ := hl
    obtain ⟨_, hnd, _⟩ := of_perm hp
    rcases l with _ | ⟨a, t⟩
    · simp at h0
    simp at h0
    subst h0
    have htpos : ∀ x ∈ t, 0 < x := by
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | h
      · exact absurd hx (List.nodup_cons.mp hnd).1
      · exact h
    simp [map_pred_succ htpos]

/-- relabelling that leaves room for the value `1` -/
def g (v : ℕ) : ℕ := if v = 0 then 0 else v + 1
/-- its inverse away from `1` -/
def g' (v : ℕ) : ℕ := if v = 0 then 0 else v - 1

lemma g_smono : StrictMono g := by
  intro a b h
  unfold g
  split_ifs <;> omega

lemma g'_g (v : ℕ) : g' (g v) = v := by unfold g g'; by_cases h : v = 0 <;> simp [h]

lemma g_g' {v : ℕ} (hv : v ≠ 1) : g (g' v) = v := by unfold g g'; split_ifs <;> omega

lemma g_ne_one (v : ℕ) : g v ≠ 1 := by unfold g; split_ifs <;> omega

lemma inC_append_one (q : List ℕ) : InC (q.map g ++ [1]) ↔ InC q := by
  rw [inC_append_iff, inC_map g_smono]
  rintro ⟨a, _, b, hb, hab, hb1⟩
  omega

lemma head1_eq (m w : ℕ) (hm : 1 ≤ m) :
    (((Perms (m + 1)).filter (HP (m + 1) w)).filter (fun l => ¬ l.head? = some 0)).card =
      ((Perms (1 + 1 + m)).filter (UP 1 m w)).card := by
  rw [Finset.filter_filter]
  apply Finset.card_nbij' (fun q => q.map g ++ [1]) (fun l => l.dropLast.map g')
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    obtain ⟨hp, ⟨hC, hw, hinc⟩, h0⟩ := hq
    obtain ⟨hlen, hnd, hlt⟩ := of_perm hp
    have hnd' : (q.map g ++ [1]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd.map g_smono.injective, List.nodup_singleton 1, ?_⟩
      intro a ha b hb
      simp at ha hb
      obtain ⟨y, _, rfl⟩ := ha
      rw [hb]
      exact g_ne_one y
    refine ⟨perm_of (by simp [hlen]; omega) hnd' ?_, (inC_append_one q).mpr hC, ?_, ?_, ?_,
      by omega, ?_⟩
    · intro x hx
      simp at hx
      rcases hx with ⟨y, hy, rfl⟩ | rfl
      · have := hlt y hy; unfold g; split_ifs <;> omega
      · omega
    · intro i hi hi'
      subst hi'
      simp [List.getElem_append_right, hlen]
    · intro i j hi hj hij hia hja
      exfalso
      have hi0 : (q.map g ++ [1])[i] = 0 := by omega
      have hj0 : (q.map g ++ [1])[j] = 0 := by omega
      have := (hnd'.getElem_inj_iff (i := i) (j := j)).mp (hi0.trans hj0.symm)
      omega
    · intro _ i hi hi0
      subst hi0
      have hq0 : 0 < q.length := by omega
      rw [List.getElem_append_left (by simpa using hq0)]
      simp only [List.getElem_map]
      have : q[0] ≠ 0 := by
        intro h
        apply h0
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq0, h]
      unfold g; split_ifs <;> omega
    · rw [incPre_append (by simp; omega), incPre_map g_smono]; exact hinc
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
    obtain ⟨hp, hC, hlast, _, hfirst, hw, hinc⟩ := hl
    obtain ⟨hlen, hnd, hlt⟩ := of_perm hp
    have hne : l ≠ [] := by
      intro h; subst h; simp at hlen; omega
    have hl1 : l[l.length - 1]'(by omega) = 1 := hlast _ _ (by omega)
    have hdec := decomp_last hne
    rw [hl1] at hdec
    set d := l.dropLast with hd
    have hd1 : ∀ x ∈ d, x ≠ 1 := by
      intro x hx hx1
      subst hx1
      rw [hdec, List.nodup_append] at hnd
      exact absurd (hnd.2.2 1 hx 1 (by simp)) (by simp)
    have hdg : (d.map g').map g = d := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id d]
      apply List.map_congr_left
      intro x hx
      exact g_g' (hd1 x hx)
    have hl' : l = (d.map g').map g ++ [1] := by rw [hdg]; exact hdec
    have hdlen : d.length = m + 1 := by
      have := congrArg List.length hdec; simp at this; omega
    have hwm : w ≤ m + 1 := by
      by_contra hwm
      have h1 := hinc m (m + 1) (by omega) (by omega) (by omega)
      have h2 := hinc (m - 1) m (by omega) (by omega) (by omega)
      have e : l[m + 1] = 1 := by
        have := hl1; simp only [hlen] at this
        simpa [show 1 + 1 + m - 1 = m + 1 by omega] using this
      omega
    rw [hl'] at hC hinc hfirst
    refine ⟨perm_of (by simp [hdlen]) ?_ ?_, ⟨(inC_append_one _).mp hC, hwm, ?_⟩, ?_⟩
    · rw [hdec, List.nodup_append] at hnd
      refine hnd.1.map_on ?_
      intro x hx y hy hxy
      have h1 := g_g' (hd1 x hx)
      have h2 := g_g' (hd1 y hy)
      rw [← h1, ← h2, hxy]
    · intro x hx
      simp at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have h1 : y ∈ l := by rw [hdec]; simp [hy]
      have := hlt y h1
      have := hd1 y hy
      unfold g'; split_ifs <;> omega
    · rwa [incPre_append (by simp; omega), incPre_map g_smono] at hinc
    · intro h
      have hq0 : 0 < (d.map g').length := by simp; omega
      have hv := hfirst (by omega) 0 (by simp) rfl
      rw [List.getElem_append_left (by simpa using hq0)] at hv
      simp only [List.getElem_map] at hv
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq0] at h
      simp only [Option.some.injEq] at h
      apply hv
      simp only [List.getElem_map] at h
      rw [h]; rfl
  · intro q _
    simp [List.map_map, Function.comp_def, g'_g]
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl
    obtain ⟨hp, _, hlast, _⟩ := hl
    obtain ⟨hlen, hnd, _⟩ := of_perm hp
    have hne : l ≠ [] := by
      intro h; subst h; simp at hlen; omega
    have hl1 : l[l.length - 1]'(by omega) = 1 := hlast _ _ (by omega)
    have hdec := decomp_last hne
    rw [hl1] at hdec
    have hd1 : ∀ x ∈ l.dropLast, x ≠ 1 := by
      intro x hx hx1
      subst hx1
      rw [hdec, List.nodup_append] at hnd
      exact absurd (hnd.2.2 1 hx 1 (by simp)) (by simp)
    simp only
    conv_rhs => rw [hdec]
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.dropLast]
    apply List.map_congr_left
    intro x hx
    exact g_g' (hd1 x hx)

end A022558H2

open A022558H2 Classical in
theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H2 := by
  intro h u hh hu m w hm
  refine ⟨?_, ?_⟩
  · rw [hu, hh, u_card, h_card]
    exact_mod_cast u0_eq m w hm
  · rw [hu, hh, hh, u_card, h_card, h_card]
    have e := Finset.card_filter_add_card_filter_not
      (s := (A022558C.Perms (m + 1)).filter (HP (m + 1) w)) (fun l => l.head? = some 0)
    rw [head0_eq, head1_eq m w hm] at e
    rw [← e]
    push_cast
    ring
