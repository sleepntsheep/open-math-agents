import OMAReductions.R_oeis_a022558_R1_H2_R1
import Mathlib

-- ===== Base =====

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


-- ===== Lists =====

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


-- ===== H3Defs =====

/-!
Shared definitions and sub-lemma statements for `H3` (the linear law in `l`).

Marked words: a high word `π` (a permutation of `range a`, as a list) with a cut set
`D ⊆ Ioo 0 a`; `mword π D` shifts the highs up by `D.card + 1`, inserts the markers
`0, 1, ...` after the `i`-th high letter for each `i ∈ D`, and appends the pivot `D.card`.
-/

namespace A022558H3

open A022558C Classical

/-- auxiliary: `i` = number of letters already read, `c` = next marker value, `sh` = shift -/
def mwAux (D : Finset ℕ) (sh : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, c => [c]
  | x :: xs, i, c =>
    if i + 1 ∈ D then (x + sh) :: c :: mwAux D sh xs (i + 1) (c + 1)
    else (x + sh) :: mwAux D sh xs (i + 1) c

/-- the marked word of a high word `π` with cut set `D` (markers then pivot below all highs) -/
def mword (π : List ℕ) (D : Finset ℕ) : List ℕ := mwAux D (D.card + 1) π 0 0

/-- validity of a marked word -/
def Valid (π : List ℕ) (D : Finset ℕ) : Prop := InC (mword π D)

/-- cut sets with `d` internal cuts for a word of length `a` -/
def Cuts (a d : ℕ) : Finset (Finset ℕ) := (Finset.Ioo 0 a).powersetCard d

/-- `G d w m`: valid high words of length `m` with `d` cuts, increasing on the first `w`
letters and with every cut at or after `w` (and `w ≤ m`). -/
noncomputable def G (d w m : ℕ) : ℕ :=
  ((Perms m ×ˢ Cuts m d).filter (fun x : List ℕ × Finset ℕ =>
    Valid x.1 x.2 ∧ IncPre w x.1 ∧ w ≤ m ∧ ∀ g ∈ x.2, w ≤ g)).card

/-- the number of nonempty members of `C` of length `n` -/
noncomputable def bC (n : ℕ) : ℕ := ((Perms n).filter (fun l => InC l)).card

/-- standardization -/
def std (l : List ℕ) : List ℕ := l.map (fun x => (l.filter (· < x)).length)

/-- exposure of the top `q` letters of a marked word `(σ, E)` (PDF Section 1) -/
def Exposed (q : ℕ) (σ : List ℕ) (E : Finset ℕ) : Prop :=
  q ≤ σ.length ∧
  (∀ i j (hi : i < σ.length) (hj : j < σ.length), i < j → σ.length ≤ σ[i] + q →
      σ.length ≤ σ[j] + q → σ[i] < σ[j] ∧ ∀ g ∈ E, ¬ (i < g ∧ g ≤ j)) ∧
  ¬ ∃ i e j c, ∃ (hi : i < σ.length) (he : e < σ.length) (hj : j < σ.length)
      (hc : c < σ.length), i < e ∧ e < j ∧ j < c ∧ σ.length ≤ σ[i] + q ∧
      σ.length ≤ σ[j] + q ∧ σ[e] + q < σ.length ∧ σ[c] + q < σ.length ∧ σ[e] < σ[c]

/-- `s(S)`: the largest number of exposed top letters -/
noncomputable def expo (σ : List ℕ) (E : Finset ℕ) : ℕ :=
  Nat.findGreatest (fun q => Exposed q σ E) σ.length

/-- `k(P)`: active value slots above the minimum `0` of a prefix `(π, D)` of length `a`:
the slot `v ∈ [1, a]` is active when marking the end of `π`, appending a letter in the slot,
and then the pivot, gives a valid word. -/
noncomputable def kslot (π : List ℕ) (D : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 π.length).filter (fun v =>
    Valid (π.map (fun x => if v ≤ x then x + 1 else x) ++ [v]) (insert π.length D))).card

/-- valid joins of a prefix `(π, D)` and a suffix `(σ, E)` across a new cut -/
noncomputable def joins (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ) : ℕ :=
  ((Perms (π.length + σ.length)).filter (fun ρ =>
    std (ρ.take π.length) = π ∧ std (ρ.drop π.length) = σ ∧
    Valid ρ (D ∪ {π.length} ∪ E.image (· + π.length)))).card

/-- eligible prefixes: length `a`, `d` cuts, valid, increasing through `w`, cuts at or after `w` -/
noncomputable def Pre (d w a : ℕ) : Finset (List ℕ × Finset ℕ) :=
  (Perms a ×ˢ Cuts a d).filter (fun x =>
    Valid x.1 x.2 ∧ IncPre w x.1 ∧ w ≤ a ∧ ∀ g ∈ x.2, w ≤ g)

/-- valid suffixes of length `b` with `e` internal cuts -/
noncomputable def Suf (e b : ℕ) : Finset (List ℕ × Finset ℕ) :=
  (Perms b ×ˢ Cuts b e).filter (fun x => Valid x.1 x.2)

/-- nonempty suffixes with `e` cuts and at least `q` exposed letters (`H_q`, `E_q`) -/
noncomputable def Sf (e q b : ℕ) : ℕ :=
  ((Suf e b).filter (fun x => 0 < b ∧ q ≤ expo x.1 x.2)).card

end A022558H3


-- ===== H3_udecomp =====

/-! Proof of `A022558H3.u_decomp`: cores decompose into marked high words and compositions. -/

namespace A022558H3

open A022558C OMA.S_oeis_a022558 Classical

/-! From permutations to lists (adapted from H2) -/

lemma ud_inC_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3]) ↔ InC (L p) := by
  rw [avoids_iff, avoids_iff]
  rfl

lemma ud_incPre_iff {n w : ℕ} (p : Equiv.Perm (Fin n)) :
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

/-- list form of the conditions defining a core -/
def UPd (a m w : ℕ) (l : List ℕ) : Prop :=
  InC l ∧ (∀ i (hi : i < l.length), i = a + m → l[i] = a) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < a → l[j] < a → l[i] < l[j]) ∧
    (0 < a → ∀ i (hi : i < l.length), i = 0 → l[i] ≠ 0) ∧ w ≤ a + 1 + m ∧ IncPre w l

lemma ud_card (a m w : ℕ) :
    Nat.card {p : Equiv.Perm (Fin (a + 1 + m)) //
        AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (a + 1 + m), i.val = a + m → (p i).val = a) ∧
          (∀ i j : Fin (a + 1 + m), i < j → (p i).val < a → (p j).val < a → p i < p j) ∧
          (0 < a → ∀ i : Fin (a + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ a + 1 + m ∧ ∀ i j : Fin (a + 1 + m), i < j → j.val < w → p i < p j} =
      ((Perms (a + 1 + m)).filter (UPd a m w)).card := by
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
  rw [UPd, ← ud_inC_iff, ← ud_incPre_iff, ← e1, ← e2, ← e3]
  tauto

lemma ud_perm_of {l : List ℕ} {n : ℕ} (hlen : l.length = n) (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < n) : l ∈ Perms n := mem_Perms.mpr ((perm_range_iff l).mpr ⟨hlen, hnd, hlt⟩)

lemma ud_of_perm {l : List ℕ} {n : ℕ} (h : l ∈ Perms n) :
    l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n := (perm_range_iff l).mp (mem_Perms.mp h)

/-! The core builder -/

/-- `bld sh π c v`: highs `π` shifted by `sh`, after the `i`-th high a block of `c_i` lows,
starting from value `v`, and finally the pivot. -/
def bld (sh : ℕ) : List ℕ → List ℕ → ℕ → List ℕ
  | [], _, v => [v]
  | _ :: _, [], _ => []
  | x :: xs, k :: ks, v => (x + sh) :: (List.range' v k ++ bld sh xs ks (v + k))

@[simp] lemma bld_nil (sh : ℕ) (c : List ℕ) (v : ℕ) : bld sh [] c v = [v] := by
  cases c <;> rfl

@[simp] lemma bld_cons (sh x : ℕ) (xs : List ℕ) (k : ℕ) (ks : List ℕ) (v : ℕ) :
    bld sh (x :: xs) (k :: ks) v = (x + sh) :: (List.range' v k ++ bld sh xs ks (v + k)) := rfl

lemma bld_perm (sh : ℕ) : ∀ (π c : List ℕ) (v : ℕ), π.length = c.length →
    (bld sh π c v).Perm (π.map (· + sh) ++ List.range' v (c.sum + 1))
  | [], [], v, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, k :: ks, v, h => by
    simp only [bld_cons, List.map_cons, List.sum_cons, List.cons_append]
    refine List.Perm.cons _ ?_
    have ih := bld_perm sh xs ks (v + k) (by simpa using h)
    refine ((ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)).trans ?_
    rw [List.range'_append_1, show k + (ks.sum + 1) = k + ks.sum + 1 by omega]

lemma bld_length (sh : ℕ) (π c : List ℕ) (v : ℕ) (h : π.length = c.length) :
    (bld sh π c v).length = π.length + c.sum + 1 := by
  rw [(bld_perm sh π c v h).length_eq]
  simp; omega

lemma bld_mem {sh : ℕ} {π c : List ℕ} {v : ℕ} (h : π.length = c.length) {y : ℕ} :
    y ∈ bld sh π c v ↔ (∃ x ∈ π, y = x + sh) ∨ (v ≤ y ∧ y ≤ v + c.sum) := by
  rw [(bld_perm sh π c v h).mem_iff]
  simp only [List.mem_append, List.mem_map, List.mem_range'_1]
  constructor
  · rintro (⟨x, hx, rfl⟩ | h2)
    · exact Or.inl ⟨x, hx, rfl⟩
    · right; omega
  · rintro (⟨x, hx, rfl⟩ | h2)
    · exact Or.inl ⟨x, hx, rfl⟩
    · right; omega

lemma bld_nodup {sh : ℕ} {π c : List ℕ} {v : ℕ} (h : π.length = c.length) (hπ : π.Nodup)
    (hsh : v + c.sum < sh) : (bld sh π c v).Nodup := by
  rw [(bld_perm sh π c v h).nodup_iff, List.nodup_append]
  refine ⟨hπ.map (fun a b hab => by simpa using hab), List.nodup_range', ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_range'_1] at ha hb
  obtain ⟨x, _, rfl⟩ := ha
  omega

lemma bld_last (sh : ℕ) : ∀ (π c : List ℕ) (v : ℕ), π.length = c.length →
    ∃ A, bld sh π c v = A ++ [v + c.sum]
  | [], [], v, _ => ⟨[], by simp⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, k :: ks, v, h => by
    obtain ⟨A, hA⟩ := bld_last sh xs ks (v + k) (by simpa using h)
    refine ⟨(x + sh) :: (List.range' v k ++ A), ?_⟩
    rw [bld_cons, hA]
    simp [Nat.add_assoc]

/-! Inflation of a letter -/

/-- replace the letter `a` by `a, a + 1` and shift the letters above `a` -/
def infl (a : ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap (fun x => if x < a then [x] else if x = a then [a, a + 1] else [x + 1])

@[simp] lemma infl_nil (a : ℕ) : infl a [] = [] := rfl

lemma infl_cons (a x : ℕ) (L : List ℕ) :
    infl a (x :: L) = (if x < a then [x] else if x = a then [a, a + 1] else [x + 1]) ++ infl a L := by
  simp [infl]

lemma infl_append (a : ℕ) (L M : List ℕ) : infl a (L ++ M) = infl a L ++ infl a M := by
  simp [infl]

lemma infl_low (a : ℕ) (L : List ℕ) (h : ∀ x ∈ L, x < a) : infl a L = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [infl_cons, if_pos (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]
    rfl

lemma infl_high (a : ℕ) (L : List ℕ) (h : ∀ x ∈ L, a < x) : infl a L = L.map (· + 1) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := h x (by simp)
    rw [infl_cons, if_neg (by omega), if_neg (by omega), ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- relabelling fixing `a` -/
def hA (a : ℕ) (x : ℕ) : ℕ := if x ≤ a then x else x + 1
/-- relabelling sending `a` to `a + 1` -/
def hB (a : ℕ) (x : ℕ) : ℕ := if x < a then x else x + 1

lemma hA_mono (a : ℕ) : StrictMono (hA a) := by
  intro x y h; unfold hA; split_ifs <;> omega

lemma hB_mono (a : ℕ) : StrictMono (hB a) := by
  intro x y h; unfold hB; split_ifs <;> omega

lemma infl_of_not_mem (a : ℕ) (L : List ℕ) (h : a ∉ L) : infl a L = L.map (hA a) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx : x ≠ a := fun e => h (by simp [e])
    rw [infl_cons, ih (fun hm => h (by simp [hm]))]
    simp only [List.map_cons, hA]
    split_ifs <;> first | omega | rfl

lemma map_hA_eq_hB (a : ℕ) (L : List ℕ) (h : a ∉ L) : L.map (hA a) = L.map (hB a) := by
  apply List.map_congr_left
  intro x hx
  have : x ≠ a := fun e => h (e ▸ hx)
  unfold hA hB; split_ifs <;> omega

/-- the key property of the two patterns: no adjacent ascent without a value in between -/
lemma pat_gap {P : List ℕ} (hP : P = P1 ∨ P = P2) (k : ℕ) (hk : k + 1 < P.length) :
    P[k + 1] < P[k] ∨ ∃ c, ∃ hc : c < P.length, P[k] < P[c] ∧ P[c] < P[k + 1] := by
  rcases hP with rfl | rfl
  · have hk' : k < 3 := by simp [P1] at hk; omega
    interval_cases k
    · left; simp [P1]
    · right; exact ⟨0, by simp [P1], by simp [P1], by simp [P1]⟩
    · left; simp [P1]
  · have hk' : k < 5 := by simp [P2] at hk; omega
    interval_cases k
    · left; simp [P2]
    · right; exact ⟨3, by simp [P2], by simp [P2], by simp [P2]⟩
    · left; simp [P2]
    · right; exact ⟨0, by simp [P2], by simp [P2], by simp [P2]⟩
    · left; simp [P2]

lemma no_adj_occ {P : List ℕ} (hP : P = P1 ∨ P = P2) (s1 r : List ℕ) (a : ℕ)
    (h : SameOrd (s1 ++ a :: (a + 1) :: r) P) : False := by
  obtain ⟨hlen, hord⟩ := h
  set s := s1 ++ a :: (a + 1) :: r with hs
  have hsl : s.length = s1.length + 2 + r.length := by simp [hs]; omega
  have hk : s1.length + 1 < P.length := by omega
  have e0 : s[s1.length]'(by omega) = a := by simp [hs]
  have e1 : s[s1.length + 1]'(by omega) = a + 1 := by
    simp [hs, List.getElem_append_right]
  rcases pat_gap hP s1.length hk with h1 | ⟨c, hc, h1, h2⟩
  · have := (hord (s1.length + 1) s1.length (by omega) (by omega) hk (by omega)).mpr h1
    rw [e0, e1] at this
    omega
  · have h3 := (hord s1.length c (by omega) (by omega) (by omega) hc).mpr h1
    have h4 := (hord c (s1.length + 1) (by omega) (by omega) hc hk).mpr h2
    rw [e0] at h3
    rw [e1] at h4
    omega

lemma occ_infl {P : List ℕ} (hP : P = P1 ∨ P = P2) (a : ℕ) (u v : List ℕ) (hu : a ∉ u)
    (hv : a ∉ v) (h : Occ P (u.map (hA a) ++ a :: (a + 1) :: v.map (hA a))) :
    Occ P (u ++ a :: v) := by
  obtain ⟨s, hsub, hord⟩ := h
  obtain ⟨s1, s2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
  rcases List.sublist_cons_iff.mp h2 with h3 | ⟨r, rfl, h3⟩
  · -- `a` skipped
    have : (u ++ a :: v).map (hB a) = u.map (hA a) ++ (a + 1) :: v.map (hA a) := by
      rw [List.map_append, List.map_cons, map_hA_eq_hB a u hu, map_hA_eq_hB a v hv]
      simp [hB]
    rw [← occ_map (hB_mono a), this]
    exact ⟨s1 ++ s2, List.Sublist.append h1 h3, hord⟩
  · rcases List.sublist_cons_iff.mp h3 with h4 | ⟨r', rfl, h4⟩
    · have : (u ++ a :: v).map (hA a) = u.map (hA a) ++ a :: v.map (hA a) := by
        simp [hA]
      rw [← occ_map (hA_mono a), this]
      exact ⟨s1 ++ a :: r, List.Sublist.append h1 (h4.cons_cons a), hord⟩
    · exact (no_adj_occ hP s1 r' a hord).elim

lemma inC_infl (a : ℕ) (L : List ℕ) (hL : L.Nodup) : InC (infl a L) ↔ InC L := by
  by_cases ha : a ∈ L
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    have hu : a ∉ u := fun h => by
      have := (List.nodup_append.mp hL).2.2 a h a (by simp)
      exact this rfl
    have hv : a ∉ v := fun h => by
      have := (List.nodup_middle.mp hL)
      exact (List.nodup_cons.mp this).1 (by simp [h])
    have e : infl a (u ++ a :: v) = u.map (hA a) ++ a :: (a + 1) :: v.map (hA a) := by
      rw [infl_append, infl_cons, infl_of_not_mem a u hu, infl_of_not_mem a v hv]
      simp
    rw [e]
    constructor
    · intro hC
      rw [← inC_map (hA_mono a)]
      refine inC_of_sublist ?_ hC
      have : (u ++ a :: v).map (hA a) = u.map (hA a) ++ a :: v.map (hA a) := by simp [hA]
      rw [this]
      exact List.Sublist.append (List.Sublist.refl _) ((List.sublist_cons_self _ _).cons_cons a)
    · rintro ⟨h1, h2⟩
      exact ⟨fun o => h1 (occ_infl (Or.inl rfl) a u v hu hv o),
        fun o => h2 (occ_infl (Or.inr rfl) a u v hu hv o)⟩
  · rw [infl_of_not_mem a L ha, inC_map (hA_mono a)]

/-! Inflating blocks of a built core -/

lemma range'_map_succ (v k : ℕ) : (List.range' v k).map (· + 1) = List.range' (v + 1) k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, ih, List.range'_succ]

lemma bld_map_succ (sh : ℕ) : ∀ (π c : List ℕ) (v : ℕ), π.length = c.length →
    (bld sh π c v).map (· + 1) = bld (sh + 1) π c (v + 1)
  | [], [], v, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, k :: ks, v, h => by
    simp only [bld_cons, List.map_cons, List.map_append, range'_map_succ]
    rw [bld_map_succ sh xs ks (v + k) (by simpa using h)]
    simp only [show v + k + 1 = v + 1 + k by omega, show x + sh + 1 = x + (sh + 1) by omega]

lemma range'_snoc (v k : ℕ) : List.range' v (k + 1) = List.range' v k ++ [v + k] := by
  rw [List.range'_concat]; simp

lemma infl_block (v k : ℕ) : infl (v + k) (List.range' v (k + 1)) = List.range' v (k + 2) := by
  rw [range'_snoc, infl_append, infl_low _ _ (fun y hy => by simp at hy; omega),
    show k + 2 = k + 1 + 1 by rfl, range'_snoc, range'_snoc]
  simp [infl_cons, Nat.add_assoc]

lemma infl_bld_high (sh : ℕ) (xs c2 : List ℕ) (a v : ℕ) (hlen : xs.length = c2.length)
    (hv : a < v) (hsh : a < sh) :
    infl a (bld sh xs c2 v) = bld (sh + 1) xs c2 (v + 1) := by
  rw [infl_high _ _ (fun y hy => by
    rcases (bld_mem hlen).mp hy with ⟨z, _, rfl⟩ | hy'
    · omega
    · omega), bld_map_succ sh xs c2 _ hlen]

lemma bld_infl1 (sh : ℕ) : ∀ (c1 π : List ℕ) (k : ℕ) (c2 : List ℕ) (v : ℕ),
    π.length = c1.length + 1 + c2.length → v + (c1.sum + (k + 1) + c2.sum) < sh →
    bld (sh + 1) π (c1 ++ (k + 2) :: c2) v = infl (v + c1.sum + k) (bld sh π (c1 ++ (k + 1) :: c2) v)
  | [], [], _, _, _, h, _ => by simp at h; omega
  | [], x :: xs, k, c2, v, h, hs => by
    have hlen : xs.length = c2.length := by simp at h; omega
    simp only [List.sum_nil, Nat.zero_add, Nat.add_zero, List.nil_append, bld_cons] at hs ⊢
    rw [infl_cons, if_neg (by omega), if_neg (by omega), infl_append, infl_block,
      infl_bld_high sh xs c2 (v + k) _ hlen (by omega) (by omega)]
    simp [Nat.add_assoc]
  | _ :: _, [], _, _, _, h, _ => by simp at h; omega
  | j :: c1, x :: xs, k, c2, v, h, hs => by
    have hlen : xs.length = c1.length + 1 + c2.length := by simp at h; omega
    simp only [List.cons_append, bld_cons, List.sum_cons] at hs ⊢
    rw [infl_cons, if_neg (by omega), if_neg (by omega), infl_append,
      infl_low _ _ (fun y hy => by simp at hy; omega),
      show v + (j + c1.sum) + k = (v + j) + c1.sum + k by omega,
      ← bld_infl1 sh c1 xs k c2 (v + j) hlen (by omega)]
    simp [Nat.add_assoc]

lemma bld_infl2 (sh : ℕ) : ∀ (c1 π : List ℕ) (k : ℕ) (v : ℕ),
    π.length = c1.length + 1 → v + c1.sum + k < sh →
    bld (sh + 1) π (c1 ++ [k + 1]) v = infl (v + c1.sum + k) (bld sh π (c1 ++ [k]) v)
  | [], [], _, _, h, _ => by simp at h
  | [], x :: xs, k, v, h, hs => by
    have hxs : xs = [] := by simpa using h
    subst hxs
    simp only [List.sum_nil, Nat.add_zero, List.nil_append, bld_cons,
      bld_nil] at hs ⊢
    rw [infl_cons, if_neg (by omega), if_neg (by omega), infl_append,
      infl_low _ _ (fun y hy => by simp at hy; omega), range'_snoc]
    simp [infl_cons, Nat.add_assoc]
  | _ :: _, [], _, _, h, _ => by simp at h
  | j :: c1, x :: xs, k, v, h, hs => by
    have hlen : xs.length = c1.length + 1 := by simp at h; omega
    simp only [List.cons_append, bld_cons, List.sum_cons] at hs ⊢
    rw [infl_cons, if_neg (by omega), if_neg (by omega), infl_append,
      infl_low _ _ (fun y hy => by simp at hy; omega),
      show v + (j + c1.sum) + k = (v + j) + c1.sum + k by omega,
      ← bld_infl2 sh c1 xs k (v + j) hlen (by omega)]
    simp [Nat.add_assoc]

lemma bld_shift (sh δ : ℕ) : ∀ (π c : List ℕ) (v : ℕ), π.length = c.length → v + c.sum < sh →
    bld (sh + δ) π c v = (bld sh π c v).map (fun x => if x < sh then x else x + δ)
  | [], [], v, _, h => by simp [show v < sh by simpa using h]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: xs, k :: ks, v, h, hs => by
    simp only [bld_cons, List.map_cons, List.map_append, List.sum_cons] at hs ⊢
    rw [bld_shift sh δ xs ks (v + k) (by simpa using h) (by omega)]
    have e : (List.range' v k).map (fun x => if x < sh then x else x + δ) = List.range' v k := by
      conv_rhs => rw [← List.map_id (List.range' v k)]
      apply List.map_congr_left
      intro y hy
      simp at hy
      simp; omega
    rw [e, if_neg (by omega)]
    simp only [Nat.add_assoc]

lemma inC_bld_shift {π c : List ℕ} {v sh sh' : ℕ} (h : π.length = c.length) (hs : v + c.sum < sh)
    (hs' : v + c.sum < sh') : InC (bld sh π c v) ↔ InC (bld sh' π c v) := by
  have key : ∀ t, v + c.sum < t → (InC (bld t π c v) ↔ InC (bld (v + c.sum + 1) π c v)) := by
    intro t ht
    obtain ⟨δ, rfl⟩ : ∃ δ, t = v + c.sum + 1 + δ := ⟨t - (v + c.sum + 1), by omega⟩
    rw [bld_shift _ δ π c v h (by omega)]
    apply inC_map
    intro x y hxy
    simp only
    split_ifs <;> omega
  rw [key sh hs, key sh' hs']

lemma mw_bld (D : Finset ℕ) (sh : ℕ) : ∀ (π : List ℕ) (i c0 : ℕ),
    mwAux D sh π i c0 =
      bld sh π ((List.range' (i + 1) π.length).map (fun g => if g ∈ D then 1 else 0)) c0
  | [], i, c0 => by simp [mwAux]
  | x :: xs, i, c0 => by
    rw [List.length_cons, List.range'_succ, List.map_cons, bld_cons, mwAux]
    by_cases hi : i + 1 ∈ D
    · rw [if_pos hi, if_pos hi, mw_bld D sh xs (i + 1) (c0 + 1)]
      simp
    · rw [if_neg hi, if_neg hi, mw_bld D sh xs (i + 1) c0]
      simp

/-! Occupied gaps of a composition -/

/-- the occupied internal gaps of a composition `c` (gap `g` follows the `g`-th high) -/
noncomputable def Dc (c : List ℕ) : Finset ℕ :=
  (Finset.Ioo 0 c.length).filter (fun g => 0 < c.getD (g - 1) 0)

/-- the clamped composition: one marker in each occupied internal gap -/
noncomputable def cl (c : List ℕ) : List ℕ :=
  (List.range' 1 c.length).map (fun g => if g ∈ Dc c then 1 else 0)

lemma mem_Dc {c : List ℕ} {g : ℕ} :
    g ∈ Dc c ↔ 0 < g ∧ g < c.length ∧ 0 < c.getD (g - 1) 0 := by
  unfold Dc
  rw [Finset.mem_filter, Finset.mem_Ioo, and_assoc]

lemma Dc_sub (c : List ℕ) : Dc c ⊆ Finset.Ioo 0 c.length := Finset.filter_subset _ _

lemma getD_inner (c1 c2 : List ℕ) (x y i : ℕ) (hxy : 0 < x ↔ 0 < y) :
    0 < (c1 ++ x :: c2).getD i 0 ↔ 0 < (c1 ++ y :: c2).getD i 0 := by
  rcases lt_trichotomy i c1.length with h | h | h
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · subst h
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ le_rfl]
    simpa using hxy
  · rw [List.getD_append_right _ _ _ _ h.le, List.getD_append_right _ _ _ _ h.le]
    obtain ⟨j, hj⟩ : ∃ j, i - c1.length = j + 1 := ⟨i - c1.length - 1, by omega⟩
    rw [hj, List.getD_cons_succ, List.getD_cons_succ]

lemma Dc_inner (c1 c2 : List ℕ) (x y : ℕ) (hxy : 0 < x ↔ 0 < y) :
    Dc (c1 ++ x :: c2) = Dc (c1 ++ y :: c2) := by
  ext g
  rw [mem_Dc, mem_Dc, getD_inner c1 c2 x y _ hxy]
  simp

lemma Dc_last (c1 : List ℕ) (x y : ℕ) : Dc (c1 ++ [x]) = Dc (c1 ++ [y]) := by
  ext g
  rw [mem_Dc, mem_Dc]
  simp only [List.length_append, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [List.getD_append _ _ _ _ (by omega)] at h3 ⊢
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [List.getD_append _ _ _ _ (by omega)] at h3 ⊢

lemma sum_ind_le (D : Finset ℕ) : ∀ L : List ℕ, L.Nodup →
    (L.map (fun g => if g ∈ D then 1 else 0)).sum ≤ (L.toFinset.filter (· ∈ D)).card
  | [], _ => by simp
  | x :: L, h => by
    have ih := sum_ind_le D L (List.nodup_cons.mp h).2
    have hx : x ∉ L := (List.nodup_cons.mp h).1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    split_ifs with hD
    · rw [Finset.card_insert_of_notMem (by simp [hx])]; omega
    · omega

lemma sum_cl_le (c : List ℕ) : (cl c).sum ≤ (Dc c).card := by
  refine (sum_ind_le (Dc c) _ List.nodup_range').trans (Finset.card_le_card ?_)
  intro g hg
  exact (Finset.mem_filter.mp hg).2

lemma length_cl (c : List ℕ) : (cl c).length = c.length := by simp [cl]

lemma cl_eq_of_small (c : List ℕ) (h1 : ∀ i (hi : i < c.length), i + 1 < c.length → (c)[i] ≤ 1)
    (h2 : ∀ i (hi : i < c.length), i + 1 = c.length → (c)[i] = 0) : cl c = c := by
  apply List.ext_getElem (length_cl c)
  intro i hi hi'
  simp only [cl, List.getElem_map, List.getElem_range', Nat.one_mul]
  have hD : (1 + i) ∈ Dc c ↔ i + 1 < c.length ∧ 0 < (c)[i] := by
    rw [mem_Dc, show 1 + i - 1 = i by omega, List.getD_eq_getElem _ _ hi']
    constructor
    · rintro ⟨_, h, h'⟩; exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega, h'⟩
  by_cases hl : i + 1 < c.length
  · have := h1 i hi' hl
    by_cases hp : 0 < (c)[i]
    · rw [if_pos (hD.mpr ⟨hl, hp⟩)]; omega
    · rw [if_neg (fun hm => hp (hD.mp hm).2)]; omega
  · have := h2 i hi' (by omega)
    rw [if_neg (fun hm => hl (hD.mp hm).1)]; omega

lemma inC_bld_cl : ∀ N (c π : List ℕ) (sh sh' : ℕ), c.sum ≤ N → π.length = c.length → π.Nodup →
    c.sum < sh → (cl c).sum < sh' → (InC (bld sh π c 0) ↔ InC (bld sh' π (cl c) 0)) := by
  intro N
  induction N with
  | zero =>
    intro c π sh sh' hN hl hnd hs hs'
    have hc : cl c = c := by
      apply cl_eq_of_small
      · intro i hi _
        have := List.le_sum_of_mem (List.getElem_mem hi); omega
      · intro i hi _
        have := List.le_sum_of_mem (List.getElem_mem hi); omega
    rw [hc] at hs' ⊢
    exact inC_bld_shift hl (by omega) (by omega)
  | succ N ih =>
    intro c π sh sh' hN hl hnd hs hs'
    by_cases h1 : ∃ c1 k c2, c = c1 ++ (k + 2) :: c2
    · obtain ⟨c1, k, c2, rfl⟩ := h1
      have hcl : cl (c1 ++ (k + 2) :: c2) = cl (c1 ++ (k + 1) :: c2) := by
        unfold cl
        rw [Dc_inner c1 c2 (k + 2) (k + 1) (by omega)]
        simp
      obtain ⟨sh0, rfl⟩ : ∃ sh0, sh = sh0 + 1 := ⟨sh - 1, by simp at hs; omega⟩
      simp only [List.sum_append, List.sum_cons] at hs hN
      rw [bld_infl1 sh0 c1 π k c2 0 (by simp at hl; omega) (by omega), inC_infl _ _
        (bld_nodup (by simpa using hl) hnd (by simp; omega)), hcl]
      exact ih _ π sh0 sh' (by simp; omega) (by simpa using hl) hnd (by simp; omega)
        (by rwa [← hcl])
    · by_cases h2 : ∃ c1 k, c = c1 ++ [k + 1]
      · obtain ⟨c1, k, rfl⟩ := h2
        have hcl : cl (c1 ++ [k + 1]) = cl (c1 ++ [k]) := by
          unfold cl
          rw [Dc_last c1 (k + 1) k]
          simp
        obtain ⟨sh0, rfl⟩ : ∃ sh0, sh = sh0 + 1 := ⟨sh - 1, by simp at hs; omega⟩
        simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs hN
        rw [bld_infl2 sh0 c1 π k 0 (by simp at hl; omega) (by omega), inC_infl _ _
          (bld_nodup (by simpa using hl) hnd (by simp; omega)), hcl]
        exact ih _ π sh0 sh' (by simp; omega) (by simpa using hl) hnd (by simp; omega)
          (by rwa [← hcl])
      · have hc : cl c = c := by
          apply cl_eq_of_small
          · intro i hi hi1
            by_contra hlt
            apply h1
            refine ⟨c.take i, (c)[i] - 2, c.drop (i + 1), ?_⟩
            rw [show (c)[i] - 2 + 2 = (c)[i] by omega, ← List.drop_eq_getElem_cons hi]
            exact (List.take_append_drop i c).symm
          · intro i hi hi1
            by_contra hne
            apply h2
            refine ⟨c.take i, (c)[i] - 1, ?_⟩
            rw [show (c)[i] - 1 + 1 = (c)[i] by omega]
            have := (List.take_append_drop i c).symm
            rwa [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)] at this
        rw [hc] at hs' ⊢
        exact inC_bld_shift hl (by omega) (by omega)

/-- validity of the marked word equals membership of the built core -/
lemma inC_bld_iff (π c : List ℕ) (hl : π.length = c.length) (hnd : π.Nodup) :
    InC (bld (c.sum + 1) π c 0) ↔ Valid π (Dc c) := by
  unfold Valid mword
  rw [mw_bld, Nat.zero_add, hl]
  exact inC_bld_cl c.sum c π _ _ le_rfl hl hnd (by omega)
    (by have := sum_cl_le c; omega)

/-! Initial runs -/

lemma mem_Dc_cons {k : ℕ} {q : List ℕ} {g : ℕ} :
    g ∈ Dc (k :: q) ↔ (g = 1 ∧ 0 < k ∧ q ≠ []) ∨ (2 ≤ g ∧ g - 1 ∈ Dc q) := by
  rw [mem_Dc, mem_Dc]
  simp only [List.length_cons]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases Nat.lt_or_ge g 2 with hg | hg
    · left
      have : g = 1 := by omega
      subst this
      refine ⟨rfl, by simpa using h3, ?_⟩
      intro hq; subst hq; simp at h2
    · right
      obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
      refine ⟨hg, by omega, by omega, ?_⟩
      simpa [show j + 2 - 1 = j + 1 by omega] using h3
  · rintro (⟨rfl, h2, h3⟩ | ⟨hg, h1, h2, h3⟩)
    · refine ⟨by omega, ?_, by simpa using h2⟩
      have := List.length_pos_iff.mpr h3; omega
    · obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
      refine ⟨by omega, by omega, ?_⟩
      simpa [show j + 2 - 1 = j + 1 by omega] using h3

lemma incPre_cons_iff (a : ℕ) (R : List ℕ) (w : ℕ) :
    IncPre (w + 1) (a :: R) ↔ IncPre w R ∧ (0 < w → ∀ h : 0 < R.length, a < R[0]) := by
  constructor
  · intro h
    refine ⟨fun i j hij hj hjl => ?_, fun hw hR => ?_⟩
    · have := h (i + 1) (j + 1) (by omega) (by omega) (by simp; omega)
      simpa using this
    · have := h 0 1 (by omega) (by omega) (by simp; omega)
      simpa using this
  · rintro ⟨h1, h2⟩ i j hij hj hjl
    rcases i with _ | i
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have h0 := h2 (by omega) (by simp at hjl; omega)
        rcases j with _ | j
        · exact h0
        · exact h0.trans (h1 0 (j + 1) (by omega) (by omega) (by simp at hjl; omega))
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_succ]
        exact h1 i j (by omega) (by omega) (by simp at hjl; omega)

lemma incPre_le_one {w : ℕ} {l : List ℕ} (hw : w ≤ 1) : IncPre w l :=
  fun i j hij hj _ => absurd hij (by omega)

lemma incPre_head_low {w a : ℕ} {T : List ℕ} (hT : ∀ h : 0 < T.length, T[0] < a)
    (hne : T ≠ []) (h : IncPre w (a :: T)) : w ≤ 1 := by
  by_contra hw
  have := h 0 1 (by omega) (by omega) (by simp; exact List.length_pos_iff.mpr hne)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
  have := hT (List.length_pos_iff.mpr hne)
  omega

lemma incPre_bld (sh : ℕ) : ∀ (π c : List ℕ) (v w : ℕ), π.length = c.length → π ≠ [] →
    v + c.sum < sh →
    (IncPre w (bld sh π c v) ↔ IncPre w π ∧ w ≤ π.length ∧ ∀ g ∈ Dc c, w ≤ g)
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | [x], [k], v, w, _, _, hs => by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    have hDc : Dc [k] = ∅ := by
      ext g; simp only [mem_Dc, List.length_cons, List.length_nil, Finset.notMem_empty,
        iff_false]; omega
    rw [hDc]
    simp only [bld_cons, bld_nil, List.length_cons, List.length_nil, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · intro h
      have key : ∀ t ∈ List.range' v k ++ [v + k], t < x + sh := by
        intro t ht; simp at ht; omega
      have hw : w ≤ 1 := by
        refine incPre_head_low ?_ ?_ h
        · intro h0; exact key _ (List.getElem_mem h0)
        · simp
      exact ⟨incPre_le_one hw, hw⟩
    · rintro ⟨_, hw⟩
      exact incPre_le_one hw
  | [_], _ :: _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _ :: _, [_], _, _, h, _, _ => by simp at h
  | x :: y :: ys, k :: k' :: ks, v, w, h, _, hs => by
    simp only [List.sum_cons] at hs
    have hlen : (y :: ys).length = (k' :: ks).length := by simpa using h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [bld_cons, List.range'_zero, List.nil_append, Nat.add_zero]
      rcases w with _ | w
      · simp [incPre_zero]
      have ih := incPre_bld sh (y :: ys) (k' :: ks) v w hlen (by simp) (by simp; omega)
      rw [incPre_cons_iff, ← bld_cons, ih, incPre_cons_iff]
      simp only [bld_cons, List.getElem_cons_zero, List.length_cons]
      have hD : (∀ g ∈ Dc (0 :: k' :: ks), w + 1 ≤ g) ↔ ∀ g ∈ Dc (k' :: ks), w ≤ g := by
        constructor
        · intro H g hg
          have := H (g + 1) (mem_Dc_cons.mpr (Or.inr ⟨by
            have := (mem_Dc.mp hg).1; omega, by simpa using hg⟩))
          omega
        · intro H g hg
          rcases mem_Dc_cons.mp hg with ⟨_, h0, _⟩ | ⟨hg2, hg'⟩
          · omega
          · have := H _ hg'; omega
      rw [hD]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, fun hw _ => by have := h4 hw (by simp); omega⟩, by omega, h3⟩
      · rintro ⟨⟨h1, h4⟩, h2, h3⟩
        exact ⟨⟨h1, by omega, h3⟩, fun hw _ => by have := h4 hw (by simp); omega⟩
    · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
      have h1D : 1 ∈ Dc ((k0 + 1) :: k' :: ks) := mem_Dc_cons.mpr (Or.inl ⟨rfl, by omega, by simp⟩)
      constructor
      · intro hI
        have hw : w ≤ 1 := by
          rw [bld_cons] at hI
          refine incPre_head_low ?_ ?_ hI
          · intro h0; simp [List.range'_succ]; omega
          · simp [List.range'_succ]
        refine ⟨incPre_le_one hw, by simp; omega, fun g hg => ?_⟩
        have := (mem_Dc.mp hg).1; omega
      · rintro ⟨_, _, h3⟩
        exact incPre_le_one (h3 1 h1D)

/-! Properties of built cores -/

lemma bld_pairwise (sh : ℕ) : ∀ (π c : List ℕ) (v : ℕ), π.length = c.length →
    (bld sh π c v).Pairwise (fun a b => a < sh → b < sh → a < b)
  | [], [], v, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, k :: ks, v, h => by
    have hlen : xs.length = ks.length := by simpa using h
    rw [bld_cons, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun b _ h1 _ => by omega, ?_, bld_pairwise sh xs ks (v + k) hlen, ?_⟩
    · exact (List.pairwise_lt_range' (s := v) (n := k)).imp (fun h _ _ => h)
    · intro a ha b hb _ hb'
      rw [List.mem_range'_1] at ha
      rcases (bld_mem hlen).mp hb with ⟨z, _, rfl⟩ | hb2
      · omega
      · omega

lemma bld_filter_high (sh : ℕ) : ∀ (π c : List ℕ) (v : ℕ), π.length = c.length →
    v + c.sum < sh → (bld sh π c v).filter (fun y => decide (sh ≤ y)) = π.map (· + sh)
  | [], [], v, _, hs => by simp at hs; simp; omega
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: xs, k :: ks, v, h, hs => by
    have hlen : xs.length = ks.length := by simpa using h
    simp only [List.sum_cons] at hs
    rw [bld_cons, List.filter_cons_of_pos (by simp), List.filter_append,
      bld_filter_high sh xs ks (v + k) hlen (by omega),
      List.filter_eq_nil_iff.mpr (fun a ha => by simp at ha ⊢; omega)]
    simp

lemma bld_inj_c (sh : ℕ) : ∀ (π c c' : List ℕ) (v : ℕ), π.length = c.length →
    π.length = c'.length → v + c.sum < sh → v + c'.sum < sh →
    bld sh π c v = bld sh π c' v → c = c'
  | [], c, c', _, h1, h2, _, _, _ => by
    rw [List.eq_nil_of_length_eq_zero h1.symm, List.eq_nil_of_length_eq_zero h2.symm]
  | _ :: _, [], _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _, _, _ => by simp at h
  | x :: xs, k :: ks, k' :: ks', v, h1, h2, hs1, hs2, he => by
    simp only [List.sum_cons] at hs1 hs2
    have hl1 : xs.length = ks.length := by simpa using h1
    have hl2 : xs.length = ks'.length := by simpa using h2
    simp only [bld_cons, List.cons.injEq, true_and] at he
    rcases xs with _ | ⟨y, ys⟩
    · rw [List.eq_nil_of_length_eq_zero hl1.symm, List.eq_nil_of_length_eq_zero hl2.symm] at he ⊢
      have := congrArg List.length he
      simp at this
      rw [this]
    · rcases ks with _ | ⟨j, js⟩
      · simp at hl1
      rcases ks' with _ | ⟨j', js'⟩
      · simp at hl2
      have tw : ∀ (kk : ℕ) (T : List ℕ),
          (List.range' v kk ++ (y + sh) :: T).takeWhile (fun z => decide (z < sh)) =
            List.range' v kk ∨ v + kk > sh := by
        intro kk T
        by_cases hkk : v + kk ≤ sh
        · left
          rw [List.takeWhile_append_of_pos (fun a ha => by simp at ha ⊢; omega),
            List.takeWhile_cons_of_neg (by simp)]
          simp
        · right; omega
      have e1 := tw k (List.range' (v + k) j ++ bld sh ys js (v + k + j))
      have e2 := tw k' (List.range' (v + k') j' ++ bld sh ys js' (v + k' + j'))
      simp only [bld_cons] at he
      rw [he] at e1
      have hkk : k = k' := by
        rcases e1 with e1 | e1
        · rcases e2 with e2 | e2
          · have := congrArg List.length (e1.symm.trans e2)
            simpa using this
          · omega
        · omega
      subst hkk
      have he' := List.append_cancel_left he
      rw [← bld_cons, ← bld_cons] at he'
      rw [bld_inj_c sh (y :: ys) (j :: js) (j' :: js') (v + k) hl1 hl2 (by simp at hs1 ⊢; omega)
        (by simp at hs2 ⊢; omega) he']

lemma bld_inj (sh : ℕ) (π π' c c' : List ℕ) (h1 : π.length = c.length) (h2 : π'.length = c'.length)
    (hs1 : c.sum < sh) (hs2 : c'.sum < sh) (he : bld sh π c 0 = bld sh π' c' 0) :
    π = π' ∧ c = c' := by
  have hπ : π = π' := by
    have := congrArg (List.filter (fun y => decide (sh ≤ y))) he
    rw [bld_filter_high sh π c 0 h1 (by omega), bld_filter_high sh π' c' 0 h2 (by omega)] at this
    exact List.map_injective_iff.mpr (add_left_injective sh) this
  subst hπ
  exact ⟨rfl, bld_inj_c sh π c c' 0 h1 h2 (by omega) (by omega) he⟩

lemma range'_split {A B : List ℕ} {v n : ℕ} (h : A ++ B = List.range' v n) :
    A = List.range' v A.length ∧ B = List.range' (v + A.length) (n - A.length) := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_range'] at hl
  have : List.range' v n = List.range' v A.length ++ List.range' (v + A.length) (n - A.length) := by
    rw [List.range'_append_1]; congr 1; omega
  rw [this] at h
  exact List.append_inj h (by simp)

lemma bld_exists (sh : ℕ) : ∀ n (r : List ℕ), r.length ≤ n → ∀ v j,
    r.filter (fun y => decide (y < sh)) = List.range' v (j + 1) →
    (∀ z ∈ r.getLast?, z < sh) → (r.length = 1 ∨ ∀ x ∈ r.head?, sh ≤ x) →
    ∃ π c, π.length = c.length ∧ c.sum = j ∧ r = bld sh π c v := by
  intro n
  induction n with
  | zero =>
    intro r hr v j hf _ _
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp at hf
  | succ n ih =>
    intro r hr v j hf hlast hhead
    rcases r with _ | ⟨x, r'⟩
    · simp at hf
    rcases r' with _ | ⟨y, r''⟩
    · have hx : x < sh := hlast x (by simp)
      rw [List.filter_cons_of_pos (by simpa using hx)] at hf
      have hl := congrArg List.length hf
      simp at hl
      subst hl
      simp at hf
      subst hf
      exact ⟨[], [], rfl, rfl, by simp⟩
    have hx : sh ≤ x := by
      rcases hhead with h | h
      · simp at h
      · exact h x (by simp)
    set r' := y :: r'' with hr'
    set blk := r'.takeWhile (fun z => decide (z < sh)) with hblk
    set rest := r'.dropWhile (fun z => decide (z < sh)) with hrest
    have hsplit : r' = blk ++ rest := List.takeWhile_append_dropWhile.symm
    rw [List.filter_cons_of_neg (by simpa using hx), hsplit, List.filter_append,
      List.filter_eq_self.mpr (fun a ha => List.mem_takeWhile_imp (p := fun z => decide (z < sh))
        (l := r') (by rw [← hblk]; exact ha))] at hf
    obtain ⟨hb, hfr⟩ := range'_split hf
    rcases hrs : rest with _ | ⟨z, rest'⟩
    · rw [hrs] at hfr
      simp at hfr
      have hk : blk.length = j + 1 := by
        have := congrArg List.length hf; simp [hrs] at this; omega
      refine ⟨[x - sh], [j], rfl, by simp, ?_⟩
      rw [bld_cons, bld_nil, ← range'_snoc, show x - sh + sh = x by omega]
      have e : r' = blk := by rw [hsplit, hrs, List.append_nil]
      rw [e, hb, hk]
    · have hz : sh ≤ z := by
        have := List.head_dropWhile_not (fun z => decide (z < sh)) (l := r')
          (by rw [← hrest, hrs]; simp)
        simp only [← hrest, hrs, List.head_cons] at this
        simpa using this
      have hlast' : ∀ t ∈ rest.getLast?, t < sh := by
        intro t ht
        apply hlast
        have hne' : rest ≠ [] := by rw [hrs]; simp
        have e : (x :: r').getLast? = rest.getLast? := by
          rw [show x :: r' = (x :: blk) ++ rest by rw [hsplit]; rfl,
            List.getLast?_append_of_ne_nil _ hne']
        rw [e]; exact ht
      have hne : rest.filter (fun y => decide (y < sh)) ≠ [] := by
        rw [hrs]
        obtain ⟨t, ht⟩ : ∃ t, (z :: rest').getLast? = some t := by
          cases h : (z :: rest').getLast? with
          | none => simp at h
          | some t => exact ⟨t, rfl⟩
        have htl := hlast' t (by rw [hrs]; exact ht)
        intro hnil
        have := List.filter_eq_nil_iff.mp hnil t (List.mem_of_getLast? ht)
        simp at this; omega
      have hkj : blk.length ≤ j := by
        by_contra hc
        apply hne
        rw [hfr, show j + 1 - blk.length = 0 by omega]
        rfl
      obtain ⟨π', c', h1, h2, h3⟩ := ih rest (by
          have := congrArg List.length hsplit
          simp at this hr; omega) (v + blk.length) (j - blk.length)
        (by rw [hfr]; congr 1; omega) hlast' (Or.inr (by rw [hrs]; simpa using hz))
      refine ⟨(x - sh) :: π', blk.length :: c', by simp [h1], by simp [h2]; omega, ?_⟩
      rw [bld_cons, ← h3, ← hb, show x - sh + sh = x by omega, ← hsplit]

/-! Compositions and their occupied gaps -/

/-- compositions (with zero parts allowed) of `s` into `m` parts, as lists -/
def Comps : ℕ → ℕ → Finset (List ℕ)
  | 0, s => if s = 0 then {[]} else ∅
  | m + 1, s => (Finset.range (s + 1)).biUnion (fun k => (Comps m (s - k)).image (List.cons k))

lemma mem_Comps : ∀ (m s : ℕ) (q : List ℕ), q ∈ Comps m s ↔ q.length = m ∧ q.sum = s
  | 0, s, q => by
    simp only [Comps]
    split_ifs with h
    · subst h
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, _⟩; exact List.eq_nil_of_length_eq_zero h1
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hq
      rw [List.eq_nil_of_length_eq_zero hq]
      simp; omega
  | m + 1, s, q => by
    simp only [Comps, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_Comps m]
    constructor
    · rintro ⟨k, hk, q', ⟨h1, h2⟩, rfl⟩
      simp [h1, h2]; omega
    · rintro ⟨h1, h2⟩
      rcases q with _ | ⟨k, q'⟩
      · simp at h1
      · simp at h1 h2
        exact ⟨k, by omega, q', ⟨h1, by omega⟩, rfl⟩

/-- shift a gap set down by one, forgetting gap `1` -/
def Dsh (D : Finset ℕ) : Finset ℕ := (D.filter (fun g => 2 ≤ g)).image (fun g => g - 1)

lemma mem_Dsh {D : Finset ℕ} {g : ℕ} : g ∈ Dsh D ↔ 1 ≤ g ∧ g + 1 ∈ D := by
  unfold Dsh
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, h2⟩, rfl⟩
    exact ⟨by omega, by rwa [show a - 1 + 1 = a by omega]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨g + 1, ⟨h2, by omega⟩, by omega⟩

lemma card_Dsh (D : Finset ℕ) (hD : ∀ g ∈ D, 1 ≤ g) :
    (Dsh D).card + (if 1 ∈ D then 1 else 0) = D.card := by
  unfold Dsh
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
    simp at ha hb hab; omega)]
  rw [← Finset.card_filter_add_card_filter_not (s := D) (fun g => 2 ≤ g)]
  congr 1
  split_ifs with h1
  · rw [eq_comm, Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext g
    simp only [Finset.mem_filter, Finset.mem_singleton, not_le]
    constructor
    · rintro ⟨h, h'⟩; have := hD g h; omega
    · rintro rfl; exact ⟨h1, by omega⟩
  · rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg h
    have := hD g hg
    have : g = 1 := by omega
    subst this
    exact h1 hg

lemma Dc_cons_eq {k : ℕ} {q : List ℕ} (hq : q ≠ []) {D : Finset ℕ} (hD : ∀ g ∈ D, 1 ≤ g) :
    Dc (k :: q) = D ↔ ((0 < k ↔ 1 ∈ D) ∧ Dc q = Dsh D) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [mem_Dc_cons]
      constructor
      · intro hk; exact Or.inl ⟨rfl, hk, hq⟩
      · rintro (⟨_, hk, _⟩ | ⟨h, _⟩)
        · exact hk
        · omega
    · ext g
      rw [mem_Dsh, mem_Dc_cons]
      constructor
      · intro hg
        have := (mem_Dc.mp hg).1
        exact ⟨this, Or.inr ⟨by omega, by simpa using hg⟩⟩
      · rintro ⟨h1, (⟨h, _⟩ | ⟨_, h⟩)⟩
        · omega
        · simpa using h
  · rintro ⟨h1, h2⟩
    ext g
    rw [mem_Dc_cons, h2, mem_Dsh]
    constructor
    · rintro (⟨rfl, hk, _⟩ | ⟨hg, _, h⟩)
      · exact h1.mp hk
      · rwa [show g - 1 + 1 = g by omega] at h
    · intro hg
      have := hD g hg
      rcases Nat.lt_or_ge g 2 with h | h
      · left
        have : g = 1 := by omega
        subst this
        exact ⟨rfl, h1.mpr hg, hq⟩
      · right
        exact ⟨h, by omega, by rwa [show g - 1 + 1 = g by omega]⟩

lemma hockey (e : ℕ) : ∀ s, ∑ k ∈ Finset.range (s + 1), (if 0 < k then (s - k).choose e else 0) =
    s.choose (e + 1)
  | 0 => by simp
  | s + 1 => by
    have ih := hockey e s
    rw [Finset.sum_range_succ'] at ih ⊢
    simp only [lt_irrefl, if_false, add_zero, Nat.succ_pos, if_true,
      Nat.add_sub_add_right] at ih ⊢
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.choose_succ_succ', ih]
    · ring

lemma card_Dc : ∀ (m s : ℕ) (D : Finset ℕ), D ⊆ Finset.Ioo 0 (m + 1) →
    ((Comps (m + 1) s).filter (fun q => Dc q = D)).card = s.choose D.card
  | 0, s, D, hD => by
    have hD0 : D = ∅ := by
      ext g
      simp only [Finset.notMem_empty, iff_false]
      intro hg
      have := hD hg
      simp at this
      omega
    subst hD0
    have : (Comps 1 s).filter (fun q => Dc q = ∅) = {[s]} := by
      ext q
      simp only [Finset.mem_filter, mem_Comps, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        simp at h2
        rw [h2]
      · rintro rfl
        refine ⟨⟨rfl, by simp⟩, ?_⟩
        ext g
        simp only [mem_Dc, List.length_cons, List.length_nil, Finset.notMem_empty, iff_false]
        omega
    rw [this]
    simp
  | m + 1, s, D, hD => by
    have hD1 : ∀ g ∈ D, 1 ≤ g := fun g hg => by have := hD hg; simp at this; omega
    have hsub : Dsh D ⊆ Finset.Ioo 0 (m + 1) := by
      intro g hg
      rw [mem_Dsh] at hg
      have := hD hg.2
      simp at this ⊢
      omega
    rw [show Comps (m + 1 + 1) s = (Finset.range (s + 1)).biUnion
      (fun k => (Comps (m + 1) (s - k)).image (List.cons k)) from rfl]
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · have term : ∀ k ∈ Finset.range (s + 1),
          (((Comps (m + 1) (s - k)).image (List.cons k)).filter (fun q => Dc q = D)).card =
            if (0 < k ↔ 1 ∈ D) then (s - k).choose (Dsh D).card else 0 := by
        intro k _
        rw [Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective]
        split_ifs with hk
        · rw [← card_Dc m (s - k) (Dsh D) hsub]
          congr 1
          apply Finset.filter_congr
          intro q hq
          rw [mem_Comps] at hq
          have hq0 : q ≠ [] := by intro h; rw [h] at hq; simp at hq
          rw [Dc_cons_eq hq0 hD1]
          tauto
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q hq h
          rw [mem_Comps] at hq
          have hq0 : q ≠ [] := by intro h; rw [h] at hq; simp at hq
          exact hk ((Dc_cons_eq hq0 hD1).mp h).1
      rw [Finset.sum_congr rfl term]
      have hc := card_Dsh D hD1
      by_cases h1 : 1 ∈ D
      · rw [if_pos h1] at hc
        obtain ⟨e, he⟩ : ∃ e, D.card = e + 1 := ⟨(Dsh D).card, by omega⟩
        rw [he, ← hockey e s]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 0 < k
        · rw [if_pos (iff_of_true hk h1), if_pos hk, show (Dsh D).card = e by omega]
        · rw [if_neg (fun h => hk (h.mpr h1)), if_neg hk]
      · rw [if_neg h1] at hc
        rw [Finset.sum_eq_single 0]
        · rw [if_pos (iff_of_false (lt_irrefl 0) h1), Nat.sub_zero, show (Dsh D).card = D.card by omega]
        · intro k _ hk
          rw [if_neg (fun h => h1 (h.mp (by omega)))]
        · intro h; simp at h
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq hq'
      simp only [Finset.mem_filter, Finset.mem_image] at hq hq'
      obtain ⟨⟨q1, _, rfl⟩, _⟩ := hq
      obtain ⟨⟨q2, _, h⟩, _⟩ := hq'
      exact hab (List.cons.inj h).1.symm

/-! Assembly -/

lemma core_count (l m w : ℕ) (hm : 1 ≤ m) :
    ((Perms (l + 1 + m)).filter (UPd l m w)).card =
      ((Perms m ×ˢ Comps m l).filter (fun x : List ℕ × List ℕ => Valid x.1 (Dc x.2) ∧
        IncPre w x.1 ∧ w ≤ m ∧ ∀ g ∈ Dc x.2, w ≤ g)).card := by
  symm
  apply Finset.card_nbij (fun x => bld (l + 1) x.1 x.2 0)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨⟨hπ, hc⟩, hV, hI, hwm, hD⟩ := hx
    obtain ⟨hπl, hnd, hπlt⟩ := ud_of_perm hπ
    obtain ⟨hcl, hcs⟩ := (mem_Comps _ _ _).mp hc
    obtain ⟨π, c⟩ := x
    simp only at hπl hnd hπlt hcl hcs hV hI hD ⊢
    have hl : π.length = c.length := by omega
    have hlen := bld_length (l + 1) π c 0 hl
    refine ⟨ud_perm_of (by omega) (bld_nodup hl hnd (by omega)) (fun y hy => ?_), ?_, ?_, ?_,
      ?_, by omega, ?_⟩
    · rcases (bld_mem hl).mp hy with ⟨z, hz, rfl⟩ | hy'
      · have := hπlt z hz; omega
      · omega
    · rw [← hcs, inC_bld_iff π c hl hnd]; exact hV
    · intro i hi hi'
      obtain ⟨A, hA⟩ := bld_last (l + 1) π c 0 hl
      have hAl : A.length = l + m := by
        have := congrArg List.length hA; simp at this; omega
      simp only [hA]
      rw [List.getElem_append_right (by omega)]
      simp [hcs]
    · intro i j hi hj hij hil hjl
      have := List.pairwise_iff_getElem.mp (bld_pairwise (l + 1) π c 0 hl) i j hi hj hij
      exact this (by omega) (by omega)
    · intro _ i hi hi0
      subst hi0
      rcases π with _ | ⟨x, xs⟩
      · simp at hπl; omega
      rcases c with _ | ⟨k, ks⟩
      · simp at hl
      simp
    · exact (incPre_bld (l + 1) π c 0 w hl (by rintro rfl; simp at hπl; omega) (by omega)).mpr
        ⟨hI, by omega, hD⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
    obtain ⟨hcl, hcs⟩ := (mem_Comps _ _ _).mp hx.1.2
    obtain ⟨hcl', hcs'⟩ := (mem_Comps _ _ _).mp hy.1.2
    have h1 := (ud_of_perm hx.1.1).1
    have h2 := (ud_of_perm hy.1.1).1
    obtain ⟨e1, e2⟩ := bld_inj (l + 1) x.1 y.1 x.2 y.2 (by omega) (by omega) (by omega) (by omega) hxy
    exact Prod.ext e1 e2
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨hpP, hC, hlast, hlow, hfirst, hw, hinc⟩ := hp
    obtain ⟨hpl, hnd, hplt⟩ := ud_of_perm hpP
    have hpl' : l + m < p.length := by omega
    have hpiv : p[l + m] = l := hlast (l + m) hpl' rfl
    -- the letters below `l + 1` appear in increasing order
    have hF : p.filter (fun y => decide (y < l + 1)) = List.range' 0 (l + 1) := by
      have hpw : (p.filter (fun y => decide (y < l + 1))).Pairwise (· < ·) := by
        rw [List.pairwise_filter, List.pairwise_iff_getElem]
        intro i j hi hj hij hxi hxj
        simp only [decide_eq_true_eq] at hxi hxj
        by_cases hpi : p[i] = l
        · have : i = l + m := (hnd.getElem_inj_iff).mp (hpi.trans hpiv.symm)
          omega
        · by_cases hpj : p[j] = l
          · omega
          · exact hlow i j hi hj hij (by omega) (by omega)
      have hperm : (p.filter (fun y => decide (y < l + 1))).Perm (List.range' 0 (l + 1)) := by
        rw [List.perm_ext_iff_of_nodup (hnd.filter _) List.nodup_range']
        intro a
        rw [List.mem_filter, (mem_Perms.mp hpP).mem_iff, List.mem_range, List.mem_range'_1]
        simp only [decide_eq_true_eq]
        omega
      exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hpw List.pairwise_lt_range'
    have hlast' : ∀ z ∈ p.getLast?, z < l + 1 := by
      intro z hz
      rw [List.getLast?_eq_getElem?, show p.length - 1 = l + m by omega,
        List.getElem?_eq_getElem hpl', hpiv] at hz
      simp at hz; omega
    have hhead : p.length = 1 ∨ ∀ x ∈ p.head?, l + 1 ≤ x := by
      right
      intro x hx
      rcases p with _ | ⟨y, p'⟩
      · exact absurd hpl (by simp; omega)
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      by_contra hy
      rw [List.filter_cons_of_pos (by simp; omega), List.range'_succ] at hF
      have hy0 : y = 0 := (List.cons.inj hF).1
      subst hy0
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · subst hl0
        have : (0 : ℕ) = 0 + m := (List.Nodup.getElem_inj_iff hnd (i := 0) (hi := by omega)
          (j := 0 + m) (hj := hpl')).mp (by simp only [List.getElem_cons_zero]; exact hpiv.symm)
        omega
      · exact hfirst hl0 0 (by simp) rfl (by simp)
    obtain ⟨π, c, hl, hsum, hpe⟩ := bld_exists (l + 1) p.length p le_rfl 0 l hF hlast' hhead
    have hlen := bld_length (l + 1) π c 0 hl
    rw [← hpe] at hlen
    have hπl : π.length = m := by omega
    have hpnd := hnd
    rw [hpe, (bld_perm (l + 1) π c 0 hl).nodup_iff, List.nodup_append] at hpnd
    have hπnd : π.Nodup := List.Nodup.of_map _ hpnd.1
    have hπP : π ∈ Perms m := by
      refine ud_perm_of hπl hπnd (fun x hx => ?_)
      have : x + (l + 1) ∈ p := by rw [hpe]; exact (bld_mem hl).mpr (Or.inl ⟨x, hx, rfl⟩)
      have := hplt _ this
      omega
    refine ⟨(π, c), ?_, hpe.symm⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    simp only
    have hsh : l + 1 = c.sum + 1 := by omega
    rw [hpe, hsh] at hC
    rw [hpe] at hinc
    obtain ⟨h1, h2, h3⟩ := (incPre_bld (l + 1) π c 0 w hl
      (by rintro rfl; simp at hπl; omega) (by omega)).mp hinc
    exact ⟨⟨hπP, (mem_Comps _ _ _).mpr ⟨by omega, hsum⟩⟩, (inC_bld_iff π c hl hπnd).mp hC, h1,
      by omega, h3⟩

lemma sum_side (l m w : ℕ) (hm : 1 ≤ m) :
    ((Perms m ×ˢ Comps m l).filter (fun x : List ℕ × List ℕ => Valid x.1 (Dc x.2) ∧
        IncPre w x.1 ∧ w ≤ m ∧ ∀ g ∈ Dc x.2, w ≤ g)).card =
      ∑ π ∈ Perms m, ∑ D ∈ (Finset.Ioo 0 m).powerset,
        if (Valid π D ∧ IncPre w π ∧ w ≤ m ∧ ∀ g ∈ D, w ≤ g) then l.choose D.card else 0 := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro π _
  have hmaps : ∀ c ∈ Comps m l, Dc c ∈ (Finset.Ioo 0 m).powerset := by
    intro c hc
    rw [Finset.mem_powerset]
    have := ((mem_Comps _ _ _).mp hc).1
    rw [← this]
    exact Dc_sub c
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro D hD
  rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])]
  dsimp only
  have hcard := card_Dc (m - 1) l D (by rw [show m - 1 + 1 = m by omega]; exact Finset.mem_powerset.mp hD)
  rw [show m - 1 + 1 = m by omega] at hcard
  by_cases hq : Valid π D ∧ IncPre w π ∧ w ≤ m ∧ ∀ g ∈ D, w ≤ g
  · simp [hq, hcard]
  · simp [hq]

lemma G_side (l m w : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.range m, l.choose d * G d w m =
      ∑ π ∈ Perms m, ∑ D ∈ (Finset.Ioo 0 m).powerset,
        if (Valid π D ∧ IncPre w π ∧ w ≤ m ∧ ∀ g ∈ D, w ≤ g) then l.choose D.card else 0 := by
  unfold G Cuts
  simp_rw [Finset.card_filter, Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  have hmaps : ∀ D ∈ (Finset.Ioo 0 m).powerset, D.card ∈ Finset.range m := by
    intro D hD
    have := Finset.card_le_card (Finset.mem_powerset.mp hD)
    rw [Nat.card_Ioo] at this
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  simp_rw [← Finset.powersetCard_eq_filter]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro D hD
  rw [(Finset.mem_powersetCard.mp hD).2]
  split_ifs <;> simp

theorem u_decomp' (l m w : ℕ) (hm : 1 ≤ m) :
    Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} =
      ∑ d ∈ Finset.range m, l.choose d * G d w m := by
  rw [ud_card, core_count l m w hm, sum_side l m w hm, G_side l m w hm]

end A022558H3


-- ===== H3_split =====

/-! Proof of `G_split`: split a marked word at its cut number `d + 1`. -/

namespace A022558H3

open A022558C Classical

/-! Order-isomorphic relabelling -/

lemma sameOrd_map_on {g : ℕ → ℕ} {X : Set ℕ} (hg : StrictMonoOn g X) {s t : List ℕ}
    (hs : ∀ x ∈ s, x ∈ X) : SameOrd (s.map g) t ↔ SameOrd s t := by
  unfold SameOrd
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hi hj hi' hj' => ?_⟩
    rw [← h2 i j (by simpa using hi) (by simpa using hj) hi' hj',
      hg.lt_iff_lt (hs _ (List.getElem_mem _)) (hs _ (List.getElem_mem _))]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hi hj hi' hj' => ?_⟩
    rw [hg.lt_iff_lt (hs _ (List.getElem_mem _)) (hs _ (List.getElem_mem _))]
    exact h2 i j hi hj hi' hj'

lemma occ_map_on {g : ℕ → ℕ} {l pat : List ℕ} (hg : StrictMonoOn g {x | x ∈ l}) :
    Occ pat (l.map g) ↔ Occ pat l := by
  constructor
  · rintro ⟨s, hs, ho⟩
    obtain ⟨s', hs', rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨s', hs', (sameOrd_map_on hg (fun x hx => hs'.subset hx)).mp ho⟩
  · rintro ⟨s, hs, ho⟩
    exact ⟨s.map g, hs.map g, (sameOrd_map_on hg (fun x hx => hs.subset hx)).mpr ho⟩

lemma inC_map_on {g : ℕ → ℕ} {l : List ℕ} (hg : StrictMonoOn g {x | x ∈ l}) :
    InC (l.map g) ↔ InC l := by
  unfold InC; rw [occ_map_on hg, occ_map_on hg]

lemma incPre_map_on {g : ℕ → ℕ} {l : List ℕ} (hg : StrictMonoOn g {x | x ∈ l}) {w : ℕ} :
    IncPre w (l.map g) ↔ IncPre w l := by
  constructor
  · intro h i j hij hj hjl
    have := h i j hij hj (by simpa using hjl)
    simp only [List.getElem_map] at this
    exact (hg.lt_iff_lt (List.getElem_mem _) (List.getElem_mem _)).mp this
  · intro h i j hij hj hjl
    simp only [List.getElem_map]
    exact hg (List.getElem_mem _) (List.getElem_mem _) (h i j hij hj (by simpa using hjl))

/-! Standardization -/

/-- rank of `x` in `l` -/
def rk (l : List ℕ) (x : ℕ) : ℕ := (l.filter (· < x)).length

lemma std_eq (l : List ℕ) : std l = l.map (rk l) := rfl

lemma countP_lt {p q : ℕ → Bool} {l : List ℕ} (hpq : ∀ z, p z = true → q z = true) {x : ℕ}
    (hx : x ∈ l) (hq : q x = true) (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hp, hq]; simp
      exact List.countP_mono_left (fun z _ hz => hpq z hz)
    · have := ih hx
      by_cases hy : p y = true
      · rw [if_pos hy, if_pos (hpq y hy)]; omega
      · rw [if_neg hy]; split_ifs <;> omega

lemma rk_strictMonoOn (l : List ℕ) : StrictMonoOn (rk l) {x | x ∈ l} := by
  intro x hx y hy hxy
  unfold rk
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact countP_lt (fun z hz => by simp at hz ⊢; omega) hx (by simp [hxy]) (by simp)

lemma rk_lt (l : List ℕ) {x : ℕ} (hx : x ∈ l) : rk l x < l.length := by
  unfold rk
  rw [← List.countP_eq_length_filter, ← List.countP_true]
  exact countP_lt (fun z _ => rfl) hx rfl (by simp)

lemma std_perm {l : List ℕ} (hl : l.Nodup) : std l ∈ Perms l.length := by
  rw [mem_Perms, perm_range_iff, std_eq]
  refine ⟨by simp, hl.map_on (fun x hx y hy h => (rk_strictMonoOn l).injOn hx hy h), ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact rk_lt l hy

lemma inC_std (l : List ℕ) : InC (std l) ↔ InC l := by
  rw [std_eq]; exact inC_map_on (rk_strictMonoOn l)

lemma incPre_std (l : List ℕ) {w : ℕ} : IncPre w (std l) ↔ IncPre w l := by
  rw [std_eq]; exact incPre_map_on (rk_strictMonoOn l)

/-! Structure of marked words -/

/-- number of cuts of `D` in positions `(i, i + n]` -/
noncomputable def cnt (D : Finset ℕ) (i n : ℕ) : ℕ := ((Finset.Ioc i (i + n)).filter (· ∈ D)).card

lemma cnt_zero (D : Finset ℕ) (i : ℕ) : cnt D i 0 = 0 := by simp [cnt]

lemma cnt_succ (D : Finset ℕ) (i n : ℕ) :
    cnt D i (n + 1) = (if i + 1 ∈ D then 1 else 0) + cnt D (i + 1) n := by
  unfold cnt
  have : Finset.Ioc i (i + (n + 1)) = insert (i + 1) (Finset.Ioc (i + 1) (i + 1 + n)) := by
    ext x; simp; omega
  rw [this, Finset.filter_insert]
  have hn : i + 1 ∉ (Finset.Ioc (i + 1) (i + 1 + n)).filter (· ∈ D) := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hn]; omega
  · simp

lemma mem_mwAux {D : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c y : ℕ} (hy : y ∈ mwAux D sh l i c) :
    (c ≤ y ∧ y ≤ c + cnt D i l.length) ∨ ∃ x ∈ l, y = x + sh := by
  induction l generalizing i c with
  | nil => simp [mwAux] at hy; left; simp [cnt_zero]; omega
  | cons x xs ih =>
    simp only [List.length_cons, cnt_succ]
    unfold mwAux at hy
    split_ifs at hy with h
    · rw [if_pos h]
      rcases List.mem_cons.mp hy with rfl | hy
      · right; exact ⟨x, by simp, rfl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · left; omega
      rcases ih hy with h' | ⟨z, hz, rfl⟩
      · left; omega
      · right; exact ⟨z, by simp [hz], rfl⟩
    · rw [if_neg h]
      rcases List.mem_cons.mp hy with rfl | hy
      · right; exact ⟨x, by simp, rfl⟩
      rcases ih hy with h' | ⟨z, hz, rfl⟩
      · left; omega
      · right; exact ⟨z, by simp [hz], rfl⟩

/-- the relabelling map: markers shift down by `δ`, highs are relabelled by `r` -/
def Hf (sh sh2 δ : ℕ) (r : ℕ → ℕ) (y : ℕ) : ℕ := if y < sh then y - δ else r (y - sh) + sh2

lemma mw_map (D E : Finset ℕ) (sh sh2 δ : ℕ) (r : ℕ → ℕ) (l : List ℕ) (i j c : ℕ)
    (hb : c + cnt D i l.length < sh) (hδ : δ ≤ c)
    (hE : ∀ k, 1 ≤ k → k ≤ l.length → (i + k ∈ D ↔ j + k ∈ E)) :
    (mwAux D sh l i c).map (Hf sh sh2 δ r) = mwAux E sh2 (l.map r) j (c - δ) := by
  induction l generalizing i j c with
  | nil => simp [mwAux, Hf]; omega
  | cons x xs ih =>
    simp only [List.length_cons, cnt_succ] at hb hE
    have hx : Hf sh sh2 δ r (x + sh) = r x + sh2 := by simp [Hf]
    have hEi := hE 1 le_rfl (by omega)
    simp only [List.map_cons, mwAux]
    by_cases h : i + 1 ∈ D
    · rw [if_pos h, if_pos (hEi.mp h)]
      simp only [List.map_cons, hx]
      rw [ih (i + 1) (j + 1) (c + 1) (by rw [if_pos h] at hb; omega) (by omega)
        (fun k h1 h2 => by have := hE (k + 1) (by omega) (by omega); rwa [show i + 1 + k = i + (k + 1) by omega,
          show j + 1 + k = j + (k + 1) by omega])]
      have hc : Hf sh sh2 δ r c = c - δ := by
        simp only [Hf]; rw [if_pos (by rw [if_pos h] at hb; omega)]
      rw [hc, show c + 1 - δ = c - δ + 1 by omega]
    · rw [if_neg h, if_neg (fun h' => h (hEi.mpr h'))]
      simp only [List.map_cons, hx]
      rw [ih (i + 1) (j + 1) c (by rw [if_neg h] at hb; omega) hδ
        (fun k h1 h2 => by have := hE (k + 1) (by omega) (by omega); rwa [show i + 1 + k = i + (k + 1) by omega,
          show j + 1 + k = j + (k + 1) by omega])]

lemma Hf_strictMonoOn (D : Finset ℕ) (sh sh2 δ : ℕ) (r : ℕ → ℕ) (l : List ℕ) (i c : ℕ)
    (hb : c + cnt D i l.length < sh) (hδ : δ ≤ c) (hb2 : c + cnt D i l.length < sh2 + δ)
    (hr : StrictMonoOn r {x | x ∈ l}) :
    StrictMonoOn (Hf sh sh2 δ r) {y | y ∈ mwAux D sh l i c} := by
  intro y hy z hz hyz
  simp only [Set.mem_ofPred_eq] at hy hz
  rcases mem_mwAux hy with hy | ⟨x, hx, rfl⟩ <;> rcases mem_mwAux hz with hz | ⟨x', hx', rfl⟩
  · simp only [Hf]; rw [if_pos (by omega), if_pos (by omega)]; omega
  · simp only [Hf]; rw [if_pos (by omega), if_neg (by omega)]; omega
  · omega
  · simp only [Hf]; rw [if_neg (by omega), if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    have := hr hx hx' (by omega)
    omega

lemma mw_app (D' D1 : Finset ℕ) (sh : ℕ) (l1 l2 : List ℕ) (hl1 : l1 ≠ []) (i c : ℕ)
    (hin : i + l1.length ∈ D') (h1 : ∀ k, i < k → k < i + l1.length → (k ∈ D1 ↔ k ∈ D'))
    (h2 : i + l1.length ∉ D1) :
    mwAux D' sh (l1 ++ l2) i c =
      mwAux D1 sh l1 i c ++ mwAux D' sh l2 (i + l1.length) (c + cnt D1 i l1.length + 1) := by
  induction l1 generalizing i c with
  | nil => exact absurd rfl hl1
  | cons x xs ih =>
    simp only [List.length_cons] at hin h1 h2
    rcases xs with _ | ⟨y, ys⟩
    · simp only [List.length_nil, Nat.zero_add] at hin h2
      simp [mwAux, hin, h2, cnt_succ, cnt_zero]
    · have hlen : (y :: ys).length = ys.length + 1 := rfl
      have hiff := h1 (i + 1) (by omega) (by simp)
      rw [List.cons_append, mwAux, mwAux, List.length_cons, cnt_succ]
      have ih' := ih (by simp) (i + 1)
      by_cases h : i + 1 ∈ D1
      · rw [if_pos (hiff.mp h), if_pos h, ih' (c + 1)
          (by rw [show i + 1 + (y :: ys).length = i + ((y :: ys).length + 1) by omega]; exact hin)
          (fun k hk1 hk2 => h1 k (by omega) (by omega))
          (by rw [show i + 1 + (y :: ys).length = i + ((y :: ys).length + 1) by omega]; exact h2)]
        rw [if_pos h, show i + 1 + (y :: ys).length = i + ((y :: ys).length + 1) by omega,
          show c + 1 + cnt D1 (i + 1) (y :: ys).length + 1 = c + (1 + cnt D1 (i + 1) (y :: ys).length) + 1 by omega]
        simp
      · rw [if_neg (fun h' => h (hiff.mpr h')), if_neg h, ih' c
          (by rw [show i + 1 + (y :: ys).length = i + ((y :: ys).length + 1) by omega]; exact hin)
          (fun k hk1 hk2 => h1 k (by omega) (by omega))
          (by rw [show i + 1 + (y :: ys).length = i + ((y :: ys).length + 1) by omega]; exact h2)]
        rw [if_neg h, show i + 1 + (y :: ys).length = i + ((y :: ys).length + 1) by omega, Nat.zero_add]
        simp

/-! Cut sets -/

/-- cuts after `a`, shifted down -/
noncomputable def upper (D' : Finset ℕ) (a : ℕ) : Finset ℕ := (D'.filter (a < ·)).image (· - a)

lemma mem_upper {D' : Finset ℕ} {a k : ℕ} (hk : 0 < k) : k ∈ upper D' a ↔ a + k ∈ D' := by
  unfold upper
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hax⟩, rfl⟩
    rwa [show a + (x - a) = x by omega]
  · intro h
    exact ⟨a + k, ⟨h, by omega⟩, by omega⟩

lemma upper_pos {D' : Finset ℕ} {a k : ℕ} (hk : k ∈ upper D' a) : 0 < k := by
  unfold upper at hk
  simp only [Finset.mem_image, Finset.mem_filter] at hk
  obtain ⟨x, ⟨_, hax⟩, rfl⟩ := hk
  omega

/-- reassemble a cut set from the cuts below `a`, `a`, and the shifted cuts above -/
def glue (D : Finset ℕ) (a : ℕ) (E : Finset ℕ) : Finset ℕ := D ∪ {a} ∪ E.image (· + a)

lemma mem_glue {D E : Finset ℕ} {a x : ℕ} :
    x ∈ glue D a E ↔ x ∈ D ∨ x = a ∨ (a < x ∧ x - a ∈ E) ∨ (x = a ∧ 0 ∈ E) := by
  unfold glue
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ((h | h) | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases Nat.eq_zero_or_pos y with rfl | hpos
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hy⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rwa [Nat.add_sub_cancel]⟩))
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨x - a, h2, by omega⟩
    · exact Or.inl (Or.inr h1)

lemma glue_split {D' : Finset ℕ} {a : ℕ} (ha : a ∈ D') :
    glue (D'.filter (· < a)) a (upper D' a) = D' := by
  ext x
  rw [mem_glue, Finset.mem_filter]
  constructor
  · rintro (h | rfl | ⟨h1, h2⟩ | ⟨rfl, _⟩)
    · exact h.1
    · exact ha
    · have := (mem_upper (by omega)).mp h2; rwa [show a + (x - a) = x by omega] at this
    · exact ha
  · intro hx
    rcases lt_trichotomy x a with h | rfl | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨h, (mem_upper (by omega)).mpr (by rwa [show a + (x - a) = x by omega])⟩))

lemma glue_lower {D E : Finset ℕ} {a : ℕ} (hD : ∀ x ∈ D, x < a) (hE : ∀ x ∈ E, 0 < x) :
    (glue D a E).filter (· < a) = D := by
  ext x
  rw [Finset.mem_filter, mem_glue]
  constructor
  · rintro ⟨h | rfl | ⟨h1, _⟩ | ⟨rfl, _⟩, h'⟩
    · exact h
    · omega
    · omega
    · omega
  · intro h; exact ⟨Or.inl h, hD x h⟩

lemma glue_upper {D E : Finset ℕ} {a : ℕ} (hD : ∀ x ∈ D, x < a) (hE : ∀ x ∈ E, 0 < x) :
    upper (glue D a E) a = E := by
  ext k
  constructor
  · intro hk
    have hk0 := upper_pos hk
    rw [mem_upper hk0, mem_glue] at hk
    rcases hk with h | h | ⟨_, h⟩ | ⟨h, _⟩
    · have := hD _ h; omega
    · omega
    · rwa [show a + k - a = k by omega] at h
    · omega
  · intro hk
    have hk0 := hE k hk
    rw [mem_upper hk0, mem_glue]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by rwa [show a + k - a = k by omega]⟩))

lemma card_glue {D E : Finset ℕ} {a : ℕ} (hD : ∀ x ∈ D, x < a) (hE : ∀ x ∈ E, 0 < x) :
    (glue D a E).card = D.card + 1 + E.card := by
  unfold glue
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton,
    Finset.card_image_of_injective _ (add_left_injective a)]
  · rw [Finset.disjoint_singleton_right]; intro h; have := hD a h; omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with h | h
    · have := hD _ h; omega
    · have := hE y hy; omega

/-! Restricting a valid marked word to the two sides of a cut -/

lemma upper_card {m a : ℕ} {D' : Finset ℕ} (hD' : D' ⊆ Finset.Ioo 0 m) (ham : a < m) :
    cnt D' a (m - a) = (upper D' a).card := by
  unfold cnt upper
  rw [Finset.card_image_of_injOn (fun x hx y hy h => by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy; omega)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    have := Finset.mem_Ioo.mp (hD' h2)
    exact ⟨⟨h1, by omega⟩, h2⟩

lemma lower_cnt {a : ℕ} {D : Finset ℕ} (hD : ∀ x ∈ D, 0 < x ∧ x < a) : cnt D 0 a = D.card := by
  unfold cnt
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; have := hD x h; exact ⟨⟨by omega, by omega⟩, h⟩

lemma card_split {m a : ℕ} {D' : Finset ℕ} (hD' : D' ⊆ Finset.Ioo 0 m) (ha : a ∈ D') :
    D'.card = (D'.filter (· < a)).card + 1 + (upper D' a).card := by
  conv_lhs => rw [← glue_split ha]
  exact card_glue (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx => upper_pos hx)

lemma valid_restrict {m a : ℕ} {ρ : List ℕ} {D' : Finset ℕ} (hρ : ρ.Nodup) (hm : ρ.length = m)
    (hD' : D' ⊆ Finset.Ioo 0 m) (ha : a ∈ D') (hv : Valid ρ D') :
    Valid (std (ρ.take a)) (D'.filter (· < a)) ∧ Valid (std (ρ.drop a)) (upper D' a) := by
  have ham := Finset.mem_Ioo.mp (hD' ha)
  set D := D'.filter (· < a) with hDdef
  set E := upper D' a with hEdef
  have hcard := card_split hD' ha
  rw [← hDdef, ← hEdef] at hcard
  have hDsub : ∀ x ∈ D, 0 < x ∧ x < a := by
    intro x hx
    rw [hDdef, Finset.mem_filter] at hx
    exact ⟨(Finset.mem_Ioo.mp (hD' hx.1)).1, hx.2⟩
  have htl : (ρ.take a).length = a := List.length_take_of_le (by omega)
  have hdl : (ρ.drop a).length = m - a := by simp [hm]
  have hsplit : mword ρ D' = mwAux D (D'.card + 1) (ρ.take a) 0 0 ++
      mwAux D' (D'.card + 1) (ρ.drop a) a (D.card + 1) := by
    unfold mword
    conv_lhs => rw [← List.take_append_drop a ρ]
    rw [mw_app D' D _ _ _ (by intro h; rw [h] at htl; simp at htl; omega) 0 0
      (by rw [htl, Nat.zero_add]; exact ha)
      (fun k h1 h2 => by rw [htl] at h2; rw [hDdef, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩)
      (by rw [htl, hDdef, Finset.mem_filter]; simp),
      htl, Nat.zero_add, lower_cnt hDsub, Nat.zero_add]
  have hstd1 : std (ρ.take a) = (ρ.take a).map (rk (ρ.take a)) := rfl
  have hstd2 : std (ρ.drop a) = (ρ.drop a).map (rk (ρ.drop a)) := rfl
  constructor
  · unfold Valid mword
    rw [hstd1, ← mw_map D D (D'.card + 1) (D.card + 1) 0 (rk (ρ.take a)) (ρ.take a) 0 0 0
      (by rw [htl, Nat.zero_add, lower_cnt hDsub]; omega) le_rfl (fun k _ _ => Iff.rfl),
      inC_map_on (Hf_strictMonoOn _ _ _ _ _ _ _ _ (by rw [htl, lower_cnt hDsub]; omega) le_rfl
        (by rw [htl, lower_cnt hDsub]; omega) (rk_strictMonoOn _))]
    unfold Valid at hv
    rw [hsplit] at hv
    exact inC_of_sublist (List.sublist_append_left _ _) hv
  · unfold Valid mword
    have hcE : cnt D' a (ρ.drop a).length = E.card := by rw [hdl]; exact upper_card hD' ham.2
    have hm2 := mw_map D' E (D'.card + 1) (E.card + 1) (D.card + 1) (rk (ρ.drop a)) (ρ.drop a) a 0
      (D.card + 1) (by rw [hcE]; omega) le_rfl
      (fun k h1 _ => by rw [Nat.zero_add, hEdef, mem_upper (by omega)])
    rw [Nat.sub_self] at hm2
    rw [hstd2, ← hm2,
      inC_map_on (Hf_strictMonoOn _ _ _ _ _ _ _ _ (by rw [hcE]; omega) le_rfl
        (by rw [hcE]; omega) (rk_strictMonoOn _))]
    unfold Valid at hv
    rw [hsplit] at hv
    exact inC_of_sublist (List.sublist_append_right _ _) hv

/-! Counting -/

lemma unique_rank (D' : Finset ℕ) (d : ℕ) (hd : d < D'.card) :
    ∃! a, a ∈ D' ∧ (D'.filter (· < a)).card = d := by
  have hmono : ∀ a ∈ D', ∀ b ∈ D', a < b → (D'.filter (· < a)).card < (D'.filter (· < b)).card := by
    intro a ha b hb hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩)]
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, by simp⟩
  have hlt : ∀ a ∈ D', (D'.filter (· < a)).card < D'.card := by
    intro a ha
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨a, ha, by simp⟩
  obtain ⟨a, ha, hfa⟩ := Finset.surj_on_of_inj_on_of_card_le (s := D') (t := Finset.range D'.card)
    (fun a _ => (D'.filter (· < a)).card) (fun a ha => Finset.mem_range.mpr (hlt a ha))
    (fun a b ha hb h => by
      rcases lt_trichotomy a b with hab | hab | hab
      · have := hmono a ha b hb hab; omega
      · exact hab
      · have := hmono b hb a ha hab; omega)
    (by simp) d (Finset.mem_range.mpr hd)
  refine ⟨a, ⟨ha, hfa.symm⟩, fun b ⟨hb, hfb⟩ => ?_⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · have := hmono a ha b hb hab; omega
  · exact hab.symm
  · have := hmono b hb a ha hab; omega

lemma mem_Cuts {a d : ℕ} {D : Finset ℕ} : D ∈ Cuts a d ↔ D ⊆ Finset.Ioo 0 a ∧ D.card = d :=
  Finset.mem_powersetCard

/-- the words of `G (d + 1 + e) w m` whose cut number `d + 1` is at `a` -/
noncomputable def Tset (d e w m a : ℕ) : Finset (List ℕ × Finset ℕ) :=
  (Perms m ×ˢ Cuts m (d + 1 + e)).filter (fun x =>
    (Valid x.1 x.2 ∧ IncPre w x.1 ∧ w ≤ m ∧ ∀ g ∈ x.2, w ≤ g) ∧
      (a ∈ x.2 ∧ (x.2.filter (· < a)).card = d))

lemma G_eq_sum_T (d e w m : ℕ) : G (d + 1 + e) w m = ∑ a ∈ Finset.Ioo 0 m, (Tset d e w m a).card := by
  set base := (Perms m ×ˢ Cuts m (d + 1 + e)).filter (fun x : List ℕ × Finset ℕ =>
    Valid x.1 x.2 ∧ IncPre w x.1 ∧ w ≤ m ∧ ∀ g ∈ x.2, w ≤ g) with hbase
  have hT : ∀ a, (Tset d e w m a).card =
      ∑ x ∈ base, if (a ∈ x.2 ∧ (x.2.filter (· < a)).card = d) then 1 else 0 := by
    intro a
    unfold Tset
    rw [← Finset.filter_filter, ← hbase, Finset.card_filter]
  rw [show G (d + 1 + e) w m = base.card from rfl, Finset.sum_congr rfl (fun a _ => hT a),
    Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [hbase, Finset.mem_filter, Finset.mem_product, mem_Cuts] at hx
  obtain ⟨a0, ⟨ha0, hfa0⟩, huniq⟩ := unique_rank x.2 d (by omega)
  rw [← Finset.card_filter, eq_comm, Finset.card_eq_one]
  refine ⟨a0, ?_⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩; exact huniq a h
  · rintro rfl; exact ⟨hx.1.2.1 ha0, ha0, hfa0⟩

/-- the joins condition at cut position `a` -/
def Jc (a : ℕ) (P S : List ℕ × Finset ℕ) (ρ : List ℕ) : Prop :=
  std (ρ.take a) = P.1 ∧ std (ρ.drop a) = S.1 ∧ Valid ρ (glue P.2 a S.2)

noncomputable def Uset (d e w m a : ℕ) : Finset (((List ℕ × Finset ℕ) × (List ℕ × Finset ℕ)) × List ℕ) :=
  ((Pre d w a ×ˢ Suf e (m - a)) ×ˢ Perms m).filter (fun x => Jc a x.1.1 x.1.2 x.2)

lemma card_prod_filter' {α β : Type*} (s : Finset α) (t : Finset β) (p : α × β → Prop) :
    ((s ×ˢ t).filter p).card = ∑ x ∈ s, (t.filter (fun b => p (x, b))).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

lemma card_U (d e w m a : ℕ) (ha : a < m) :
    (Uset d e w m a).card = ∑ P ∈ Pre d w a, ∑ S ∈ Suf e (m - a), joins P.1 P.2 S.1 S.2 := by
  unfold Uset
  rw [card_prod_filter', Finset.sum_product]
  refine Finset.sum_congr rfl (fun P hP => Finset.sum_congr rfl (fun S hS => ?_))
  have hPl : P.1.length = a := (mem_Perms.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1).length_eq.trans List.length_range
  have hSl : S.1.length = m - a := (mem_Perms.mp (Finset.mem_product.mp (Finset.mem_filter.mp hS).1).1).length_eq.trans List.length_range
  unfold joins
  rw [hPl, hSl, show a + (m - a) = m by omega]
  congr 1
  exact Finset.filter_congr (fun ρ _ => by unfold Jc glue; exact Iff.rfl)

lemma perm_nodup {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.Nodup :=
  (mem_Perms.mp h).nodup_iff.mpr List.nodup_range

lemma perm_len {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.length = n :=
  (mem_Perms.mp h).length_eq.trans List.length_range

lemma incPre_take {ρ : List ℕ} {w a : ℕ} (hw : w ≤ a) (ha : a ≤ ρ.length) :
    IncPre w ρ ↔ IncPre w (ρ.take a) := by
  conv_lhs => rw [← List.take_append_drop a ρ]
  exact incPre_append (by rw [List.length_take_of_le ha]; exact hw)

lemma card_T (d e w m a : ℕ) (ha0 : 0 < a) (ham : a < m) :
    (Tset d e w m a).card = (Uset d e w m a).card := by
  apply Finset.card_nbij'
    (fun x => (((std (x.1.take a), x.2.filter (· < a)), (std (x.1.drop a), upper x.2 a)), x.1))
    (fun y => (y.2, glue y.1.1.2 a y.1.2.2))
  · intro x hx
    simp only [Tset, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, mem_Cuts] at hx
    obtain ⟨⟨hρ, hD', hcard⟩, ⟨hv, hinc, hwm, hwg⟩, ha, hd⟩ := hx
    have hnd := perm_nodup hρ
    have hl := perm_len hρ
    have hres := valid_restrict hnd hl hD' ha hv
    have hcs := card_split hD' ha
    rw [Finset.mem_coe]
    unfold Uset Pre Suf
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_product, Finset.mem_product, mem_Cuts, mem_Cuts]
    unfold Jc
    refine ⟨⟨⟨⟨⟨?_, ?_, hd⟩, hres.1, ?_, hwg a ha, fun g hg => hwg g (Finset.mem_filter.mp hg).1⟩,
      ⟨?_, ?_, ?_⟩, hres.2⟩, hρ⟩, rfl, rfl, by rw [glue_split ha]; exact hv⟩
    · have := std_perm (hnd.sublist (List.take_sublist a x.1))
      rwa [List.length_take_of_le (by omega)] at this
    · intro g hg
      rw [Finset.mem_filter] at hg
      have := Finset.mem_Ioo.mp (hD' hg.1)
      exact Finset.mem_Ioo.mpr ⟨this.1, hg.2⟩
    · rw [incPre_std, ← incPre_take (hwg a ha) (by omega)]; exact hinc
    · have := std_perm (hnd.sublist (List.drop_sublist a x.1))
      rwa [List.length_drop, hl] at this
    · intro k hk
      have hk0 := upper_pos hk
      have := Finset.mem_Ioo.mp (hD' ((mem_upper hk0).mp hk))
      exact Finset.mem_Ioo.mpr ⟨hk0, by omega⟩
    · show (upper x.2 a).card = e
      omega
  · intro y hy
    rw [Finset.mem_coe] at hy
    unfold Uset Pre Suf at hy
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_product, Finset.mem_product, mem_Cuts, mem_Cuts] at hy
    unfold Jc at hy
    obtain ⟨⟨⟨⟨⟨hπ, hD, hdc⟩, hvP, hincP, hwa, hwg⟩, ⟨hσ, hE, hec⟩, hvS⟩, hρ⟩, h1, h2, hv⟩ := hy
    have hl := perm_len hρ
    have hDlt : ∀ x ∈ y.1.1.2, x < a := fun x hx => (Finset.mem_Ioo.mp (hD hx)).2
    have hEpos : ∀ x ∈ y.1.2.2, 0 < x := fun x hx => (Finset.mem_Ioo.mp (hE hx)).1
    simp only [Tset, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, mem_Cuts]
    refine ⟨⟨hρ, ?_, by rw [card_glue hDlt hEpos, hdc, hec]⟩, ⟨hv, ?_, by omega, ?_⟩, ?_,
      by rw [glue_lower hDlt hEpos, hdc]⟩
    · intro x hx
      rw [mem_glue] at hx
      rcases hx with h | rfl | ⟨h1', h2'⟩ | ⟨rfl, _⟩
      · have := Finset.mem_Ioo.mp (hD h); exact Finset.mem_Ioo.mpr ⟨this.1, by omega⟩
      · exact Finset.mem_Ioo.mpr ⟨ha0, ham⟩
      · have := Finset.mem_Ioo.mp (hE h2'); exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_Ioo.mpr ⟨ha0, ham⟩
    · rw [incPre_take hwa (by omega), ← incPre_std, h1]; exact hincP
    · intro g hg
      rw [mem_glue] at hg
      rcases hg with h | rfl | ⟨h1', _⟩ | ⟨rfl, _⟩
      · exact hwg g h
      · exact hwa
      · omega
      · exact hwa
    · rw [mem_glue]; exact Or.inr (Or.inl rfl)
  · intro x hx
    simp only [Tset, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx
    simp only
    rw [glue_split hx.2.2.1]
  · intro y hy
    rw [Finset.mem_coe] at hy
    unfold Uset Pre Suf at hy
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_product, Finset.mem_product, mem_Cuts, mem_Cuts] at hy
    unfold Jc at hy
    obtain ⟨⟨⟨⟨⟨hπ, hD, hdc⟩, _⟩, ⟨hσ, hE, hec⟩, _⟩, hρ⟩, h1, h2, hv⟩ := hy
    have hDlt : ∀ x ∈ y.1.1.2, x < a := fun x hx => (Finset.mem_Ioo.mp (hD hx)).2
    have hEpos : ∀ x ∈ y.1.2.2, 0 < x := fun x hx => (Finset.mem_Ioo.mp (hE hx)).1
    simp only
    rw [h1, h2, glue_lower hDlt hEpos, glue_upper hDlt hEpos]

theorem G_split_proof (d e w m : ℕ) :
    G (d + 1 + e) w m = ∑ a ∈ Finset.Ioo 0 m, ∑ P ∈ Pre d w a, ∑ S ∈ Suf e (m - a),
      joins P.1 P.2 S.1 S.2 := by
  rw [G_eq_sum_T]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_Ioo] at ha
  rw [card_T d e w m a ha.1 ha.2, card_U d e w m a ha.2]

end A022558H3


-- ===== H3_imin =====

/-! Proof of `imin_count`: classify members of `C` of length `n + 1` by the position of `0`. -/

namespace A022558H3

open A022558C Classical

/-- insert a new minimum at position `g` -/
def ins (σ : List ℕ) (g : ℕ) : List ℕ := (σ.take g).map (· + 1) ++ 0 :: (σ.drop g).map (· + 1)

/-- delete the minimum -/
def del (ρ : List ℕ) : List ℕ := (ρ.erase 0).map (· - 1)

lemma perms_length' {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.length = n :=
  (mem_Perms.mp h).length_eq.trans List.length_range

lemma zero_notin_map (l : List ℕ) : 0 ∉ l.map (· + 1) := by simp

lemma ins_perm {n : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms n) (g : ℕ) : ins σ g ∈ Perms (n + 1) := by
  rw [mem_Perms] at hσ ⊢
  unfold ins
  refine List.perm_middle.trans ?_
  rw [← List.map_append, List.take_append_drop, List.range_succ_eq_map]
  exact (hσ.map _).cons 0

lemma idx_ins {n : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms n) {g : ℕ} (hg : g ≤ n) :
    (ins σ g).idxOf 0 = g := by
  have hl := perms_length' hσ
  unfold ins
  rw [List.idxOf_append_of_notMem (zero_notin_map _), List.idxOf_cons_self]
  simp [hl]; omega

lemma del_ins (σ : List ℕ) (g : ℕ) : del (ins σ g) = σ := by
  unfold del ins
  rw [List.erase_append_right _ (zero_notin_map _), List.erase_cons_head, ← List.map_append,
    List.take_append_drop, List.map_map]
  conv_rhs => rw [← List.map_id σ]
  apply List.map_congr_left
  intro x _
  simp

lemma ins_del {n : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms (n + 1)) : ins (del ρ) (ρ.idxOf 0) = ρ := by
  rw [mem_Perms] at hρ
  have hnd : ρ.Nodup := hρ.nodup_iff.mpr List.nodup_range
  have h0 : (0 : ℕ) ∈ ρ := hρ.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h0
  have hA : (0 : ℕ) ∉ A := by
    intro h
    rw [List.nodup_append] at hnd
    exact hnd.2.2 0 h 0 (List.mem_cons_self) rfl
  have hB : (0 : ℕ) ∉ B := by
    rw [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.1.1
  rw [List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero]
  unfold ins del
  rw [List.erase_append_right _ hA, List.erase_cons_head, List.map_append,
    List.take_left' (by simp), List.drop_left' (by simp), List.map_map, List.map_map]
  have hid : ∀ l : List ℕ, (0 : ℕ) ∉ l → l.map ((· + 1) ∘ (· - 1)) = l := by
    intro l hl
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    have : x ≠ 0 := fun h => hl (h ▸ hx)
    simp; omega
  rw [hid A hA, hid B hB]

lemma del_perm {n : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms (n + 1)) : del ρ ∈ Perms n := by
  have h1 := ins_del hρ
  rw [mem_Perms] at hρ ⊢
  have h2 : (0 :: (del ρ).map (· + 1)).Perm (0 :: (List.range n).map Nat.succ) := by
    have := (List.perm_middle (a := 0) (l₁ := ((del ρ).take (ρ.idxOf 0)).map (· + 1))
      (l₂ := ((del ρ).drop (ρ.idxOf 0)).map (· + 1)))
    rw [← List.map_append, List.take_append_drop] at this
    rw [← List.range_succ_eq_map]
    refine this.symm.trans ?_
    unfold ins at h1
    rw [h1]; exact hρ
  have h3 := (h2.cons_inv).map (· - 1)
  simpa [List.map_map, Function.comp_def] using h3

lemma inC_ins_zero (σ : List ℕ) : InC (ins σ 0) ↔ InC σ := by
  unfold ins
  simp only [List.take_zero, List.map_nil, List.nil_append, List.drop_zero]
  rw [inC_cons_iff (fun a ha => by simp at ha; omega), inC_map (fun a b h => by simp; omega)]

lemma inC_ins_last (σ : List ℕ) : InC (ins σ σ.length) ↔ InC σ := by
  unfold ins
  rw [List.take_of_length_le le_rfl, List.drop_of_length_le le_rfl, List.map_nil,
    inC_append_iff (by simp), inC_map (fun a b h => by simp; omega)]

lemma mwAux_noD (D : Finset ℕ) (sh : ℕ) (l : List ℕ) (i c : ℕ)
    (h : ∀ k, i < k → k ≤ i + l.length → k ∉ D) : mwAux D sh l i c = l.map (· + sh) ++ [c] := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [mwAux, if_neg (h (i + 1) (by omega) (by omega)), ih (i + 1) (fun k h1 h2 => h k (by omega) (by omega))]
    simp

lemma mwAux_split (D : Finset ℕ) (sh : ℕ) (l1 l2 : List ℕ) (hl1 : l1 ≠ []) (i c : ℕ)
    (h : ∀ k, i < k → k < i + l1.length → k ∉ D) (hin : i + l1.length ∈ D) :
    mwAux D sh (l1 ++ l2) i c = l1.map (· + sh) ++ c :: mwAux D sh l2 (i + l1.length) (c + 1) := by
  induction l1 generalizing i with
  | nil => exact absurd rfl hl1
  | cons x xs ih =>
    simp only [List.length_cons] at h hin
    rcases xs with _ | ⟨y, ys⟩
    · simp only [List.length_nil] at hin
      simp [mwAux, hin]
    · have hne : i + 1 ∉ D := h (i + 1) (by omega) (by simp)
      rw [List.cons_append, mwAux, if_neg hne, ih (by simp) (i + 1)
        (fun k h1 h2 => h k (by omega) (by simp only [List.length_cons] at h2 ⊢; omega))
        (by simp only [List.length_cons] at hin ⊢; rw [show i + 1 + (ys.length + 1) = i + (ys.length + 1 + 1) by omega]; exact hin)]
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show i + 1 + (ys.length + 1) = i + (ys.length + 1 + 1) by omega]

/-- the relabelling that turns `ins` into the marked word -/
def fz (x : ℕ) : ℕ := if x = 0 then 0 else x + 1

lemma fz_mono : StrictMono fz := fun a b h => by unfold fz; split_ifs <;> omega

lemma mword_single {σ : List ℕ} {g : ℕ} (hg : 0 < g) (hgl : g < σ.length) :
    mword σ {g} = (ins σ g).map fz ++ [1] := by
  unfold mword ins
  rw [Finset.card_singleton]
  conv_lhs => rw [← List.take_append_drop g σ]
  have htl : (σ.take g).length = g := by simp; omega
  rw [mwAux_split _ _ _ _ (by intro h; rw [h] at htl; simp at htl; omega) 0 0
    (fun k h1 h2 => by rw [htl] at h2; simp; omega) (by rw [htl]; simp),
    mwAux_noD _ _ _ _ _ (fun k h1 h2 => by rw [htl] at h1; simp; omega)]
  simp [fz, Function.comp_def]

lemma valid_single {σ : List ℕ} {g : ℕ} (hg : 0 < g) (hgl : g < σ.length) :
    Valid σ {g} ↔ InC (ins σ g) := by
  unfold Valid
  rw [mword_single hg hgl, inC_append_iff, inC_map fz_mono]
  rintro ⟨a, _, b, _, hab, hb⟩
  omega

lemma card_prod_filter {α β : Type*} (s : Finset α) (t : Finset β) (p : α × β → Prop) :
    ((s ×ˢ t).filter p).card = ∑ b ∈ t, (s.filter (fun a => p (a, b))).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

lemma bC_succ (n : ℕ) :
    bC (n + 1) = ∑ g ∈ Finset.range (n + 1), ((Perms n).filter (fun σ => InC (ins σ g))).card := by
  rw [← card_prod_filter (Perms n) (Finset.range (n + 1)) (fun x => InC (ins x.1 x.2))]
  unfold bC
  symm
  apply Finset.card_nbij' (fun x => ins x.1 x.2) (fun ρ => (del ρ, ρ.idxOf 0))
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨ins_perm hx.1.1 _, hx.2⟩
  · intro ρ hρ
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hρ ⊢
    have hl := perms_length' hρ.1
    refine ⟨⟨del_perm hρ.1, ?_⟩, by rw [ins_del hρ.1]; exact hρ.2⟩
    have : ρ.idxOf 0 < ρ.length := List.idxOf_lt_length_iff.mpr
      ((mem_Perms.mp hρ.1).mem_iff.mpr (List.mem_range.mpr (by omega)))
    omega
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hx
    simp only
    rw [del_ins, idx_ins hx.1.1 (by omega)]
  · intro ρ hρ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hρ
    exact ins_del hρ.1

theorem imin_count_proof (n : ℕ) (hn : 1 ≤ n) : Sf 1 0 n + 2 * bC n = bC (n + 1) := by
  have hSf : Sf 1 0 n = ∑ g ∈ Finset.Ioo 0 n, ((Perms n).filter (fun σ => Valid σ {g})).card := by
    unfold Sf Suf Cuts
    rw [Finset.filter_filter]
    rw [Finset.filter_congr (q := fun x : List ℕ × Finset ℕ => Valid x.1 x.2)
      (fun x _ => by simp only [Nat.zero_le, and_true]; constructor <;> intro h <;> [exact h.1; exact ⟨h, by omega⟩])]
    rw [card_prod_filter, Finset.powersetCard_one, Finset.sum_map]
    rfl
  rw [hSf, bC_succ, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hmid : ∀ g ∈ Finset.Ico (0 + 1) n, ((Perms n).filter (fun σ => InC (ins σ g))).card =
      ((Perms n).filter (fun σ => Valid σ {g})).card := by
    intro g hg
    rw [Finset.mem_Ico] at hg
    congr 1
    exact Finset.filter_congr (fun σ hσ => (valid_single (by omega) (by rw [perms_length' hσ]; omega)).symm)
  rw [Finset.sum_congr rfl hmid]
  have hfirst : ((Perms n).filter (fun σ => InC (ins σ 0))).card = bC n := by
    unfold bC; congr 1; exact Finset.filter_congr (fun σ _ => inC_ins_zero σ)
  have hlast : ((Perms n).filter (fun σ => InC (ins σ n))).card = bC n := by
    unfold bC; congr 1
    exact Finset.filter_congr (fun σ hσ => by rw [← perms_length' hσ]; exact inC_ins_last σ)
  rw [hfirst, hlast, show Finset.Ico (0 + 1) n = Finset.Ioo 0 n by ext; simp; omega]
  ring

end A022558H3


-- ===== H3_econv_core =====

/-!
Core of `E_conv` (PDF Lemma 2 content, plain words only).

`Wq q m` counts plain words of length `m` in `C` with at least `q` exposed top letters whose
minimum `0` lies strictly between two of the top `q` letters, plus the increasing word when
`m = q`.  In generating functions `W_q = x Z^(q-1)` and the core says `H_1 W_q = x H_q`.
-/

namespace A022558H3

open A022558C Classical

/-- the minimum `0` sits strictly between two of the top `q` letters of `l` -/
def SplitMin (q : ℕ) (l : List ℕ) : Prop :=
  ∃ i j k, ∃ (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
    i < j ∧ j < k ∧ l[j] = 0 ∧ l.length ≤ l[i] + q ∧ l.length ≤ l[k] + q

/-- `W_q` coefficients: split words, plus the increasing word of length `q` -/
noncomputable def Wq (q m : ℕ) : ℕ :=
  ((Perms m).filter (fun l => InC l ∧ q ≤ expo l ∅ ∧ SplitMin q l)).card +
    if m = q then 1 else 0

end A022558H3


-- ===== H3_econv_comb =====

/-! Bookkeeping for `E_conv`: plain words by the position of their minimum. -/

namespace A022558H3

open A022558C Classical

/-! ### Exposure is downward closed -/

lemma ec_exposed_mono {q q' : ℕ} {σ : List ℕ} {E : Finset ℕ} (h : Exposed q σ E) (hq : q' ≤ q) :
    Exposed q' σ E := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, fun i j hi hj hij hti htj => h2 i j hi hj hij (by omega) (by omega), ?_⟩
  rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, hti, htj, hte, htc, hec⟩
  by_cases he' : σ.length ≤ σ[e] + q
  · have := (h2 i e hi he hie (by omega) he').1
    omega
  by_cases hc' : σ.length ≤ σ[c] + q
  · have := (h2 j c hj hc hjc (by omega) hc').1
    omega
  exact h3 ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, by omega, by omega, by omega, by omega, hec⟩

lemma ec_perm_lt {n : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms n) (i : ℕ) (hi : i < σ.length) :
    σ[i] < σ.length := by
  have hp := (perm_range_iff σ).mp (mem_Perms.mp hσ)
  have := hp.2.2 _ (List.getElem_mem hi)
  omega

lemma ec_exposed_zero {n : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms n) (E : Finset ℕ) : Exposed 0 σ E := by
  refine ⟨Nat.zero_le _, fun i j hi hj _ hti _ => ?_, ?_⟩
  · have := ec_perm_lt hσ i hi; omega
  · rintro ⟨i, e, j, c, hi, he, hj, hc, -, -, -, hti, -⟩
    have := ec_perm_lt hσ i hi; omega

lemma ec_expo_iff {n q : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms n) (E : Finset ℕ) :
    q ≤ expo σ E ↔ Exposed q σ E := by
  constructor
  · intro h
    unfold expo at h
    rcases Nat.eq_zero_or_pos (Nat.findGreatest (fun q => Exposed q σ E) σ.length) with h0 | h0
    · rw [show q = 0 by omega]; exact ec_exposed_zero hσ E
    · exact ec_exposed_mono (Nat.findGreatest_of_ne_zero rfl h0.ne') h
  · intro h
    exact Nat.le_findGreatest h.1 h

/-! ### Inserting a new minimum -/

/-- insert a new minimum `0` at position `p` (other letters shifted up) -/
def eins (τ : List ℕ) (p : ℕ) : List ℕ := (τ.take p).map (· + 1) ++ 0 :: (τ.drop p).map (· + 1)

lemma eins_length {τ : List ℕ} {p : ℕ} (hp : p ≤ τ.length) : (eins τ p).length = τ.length + 1 := by
  simp [eins]; omega

lemma eins_lt {τ : List ℕ} {p i : ℕ} (hp : p ≤ τ.length) (hi : i < p) :
    (eins τ p)[i]'(by rw [eins_length hp]; omega) = τ[i]'(by omega) + 1 := by
  have hl : ((τ.take p).map (· + 1)).length = p := by simp; omega
  unfold eins
  rw [List.getElem_append_left (by rw [hl]; omega)]
  simp

lemma eins_eq {τ : List ℕ} {p : ℕ} (hp : p ≤ τ.length) :
    (eins τ p)[p]'(by rw [eins_length hp]; omega) = 0 := by
  have hl : ((τ.take p).map (· + 1)).length = p := by simp; omega
  unfold eins
  rw [List.getElem_append_right (by rw [hl])]
  simp only [hl, Nat.sub_self, List.getElem_cons_zero]

lemma eins_gt {τ : List ℕ} {p i : ℕ} (hp : p ≤ τ.length) (hi : p < i) (hi' : i < τ.length + 1) :
    (eins τ p)[i]'(by rw [eins_length hp]; omega) = τ[i - 1]'(by omega) + 1 := by
  have hl : ((τ.take p).map (· + 1)).length = p := by simp; omega
  unfold eins
  rw [List.getElem_append_right (by rw [hl]; omega)]
  have h1 : i - ((τ.take p).map (· + 1)).length = (i - 1 - p) + 1 := by rw [hl]; omega
  simp only [h1, List.getElem_cons_succ, List.getElem_map, List.getElem_drop]
  congr 2; omega

/-- the embedding of old positions into new positions -/
def emb (p i : ℕ) : ℕ := if i < p then i else i + 1

lemma emb_lt_iff (p i j : ℕ) : emb p i < emb p j ↔ i < j := by
  unfold emb; split_ifs <;> omega

lemma emb_bound {p i n : ℕ} (hi : i < n) : emb p i < n + 1 := by unfold emb; split_ifs <;> omega

lemma eins_emb {τ : List ℕ} {p i : ℕ} (hp : p ≤ τ.length) (hi : i < τ.length) :
    (eins τ p)[emb p i]'(by rw [eins_length hp]; exact emb_bound hi) = τ[i] + 1 := by
  by_cases h : i < p
  · have : emb p i = i := if_pos h
    simp only [this]; exact eins_lt hp h
  · have : emb p i = i + 1 := if_neg h
    simp only [this]; rw [eins_gt hp (by omega) (by omega)]; simp

/-- every position other than `p` is an embedded old position -/
lemma emb_surj {p j n : ℕ} (hp : p ≤ n) (hj : j < n + 1) (hjp : j ≠ p) :
    ∃ i, i < n ∧ emb p i = j := by
  by_cases h : j < p
  · exact ⟨j, by omega, if_pos h⟩
  · exact ⟨j - 1, by omega, by unfold emb; rw [if_neg (by omega)]; omega⟩

/-- no pair of top-`q` letters straddles the gap `p` -/
def NS (q : ℕ) (τ : List ℕ) (p : ℕ) : Prop :=
  ∀ i j (hi : i < τ.length) (hj : j < τ.length), i < p → p ≤ j →
    τ.length ≤ τ[i] + q → τ.length ≤ τ[j] + q → False

lemma emb_ge (p i : ℕ) : i ≤ emb p i := by unfold emb; split_ifs <;> omega

lemma emb_lt_p {p i : ℕ} : emb p i < p ↔ i < p := by unfold emb; split_ifs <;> omega

lemma ec_exposed_eins_of {q : ℕ} {τ : List ℕ} {p : ℕ} (hp : p ≤ τ.length) (hq : q ≤ τ.length)
    (hns : NS q τ p) (h : Exposed q τ ∅) : Exposed q (eins τ p) ∅ := by
  obtain ⟨-, h2, h3⟩ := h
  have hL := eins_length hp
  have h0 := eins_eq hp
  refine ⟨by omega, fun i j hi hj hij hti htj => ?_, ?_⟩
  · have hip : i ≠ p := by rintro rfl; rw [h0] at hti; omega
    have hjp : j ≠ p := by rintro rfl; rw [h0] at htj; omega
    obtain ⟨i', hi', rfl⟩ := emb_surj hp (by omega : i < τ.length + 1) hip
    obtain ⟨j', hj', rfl⟩ := emb_surj hp (by omega : j < τ.length + 1) hjp
    rw [eins_emb hp hi'] at hti ⊢
    rw [eins_emb hp hj'] at htj ⊢
    have := (h2 i' j' hi' hj' ((emb_lt_iff p i' j').mp hij) (by omega) (by omega)).1
    exact ⟨by omega, fun g hg => by simp at hg⟩
  · rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, hti, htj, hte, htc, hec⟩
    have hip : i ≠ p := by rintro rfl; rw [h0] at hti; omega
    have hjp : j ≠ p := by rintro rfl; rw [h0] at htj; omega
    have hcp : c ≠ p := by rintro rfl; rw [h0] at hec; omega
    obtain ⟨i', hi', rfl⟩ := emb_surj hp (by omega : i < τ.length + 1) hip
    obtain ⟨j', hj', rfl⟩ := emb_surj hp (by omega : j < τ.length + 1) hjp
    obtain ⟨c', hc', rfl⟩ := emb_surj hp (by omega : c < τ.length + 1) hcp
    rw [eins_emb hp hi'] at hti
    rw [eins_emb hp hj'] at htj
    rw [eins_emb hp hc'] at htc hec
    by_cases hep : e = p
    · subst hep
      have a1 : i' < e := emb_lt_p.mp hie
      have a2 : e ≤ j' := by
        by_contra hh
        have := emb_lt_p.mpr (show j' < e by omega)
        omega
      exact hns i' j' hi' hj' a1 a2 (by omega) (by omega)
    · obtain ⟨e', he', rfl⟩ := emb_surj hp (by omega : e < τ.length + 1) hep
      rw [eins_emb hp he'] at hte hec
      exact h3 ⟨i', e', j', c', hi', he', hj', hc', (emb_lt_iff p _ _).mp hie,
        (emb_lt_iff p _ _).mp hej, (emb_lt_iff p _ _).mp hjc, by omega, by omega, by omega,
        by omega, by omega⟩

lemma ec_exposed_of_eins {q : ℕ} {τ : List ℕ} {p : ℕ} (hp : p ≤ τ.length) (hq : q ≤ τ.length)
    (h : Exposed q (eins τ p) ∅) : Exposed q τ ∅ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hL := eins_length hp
  refine ⟨by omega, fun i j hi hj hij hti htj => ?_, ?_⟩
  · have := h2 (emb p i) (emb p j) (by rw [hL]; exact emb_bound hi) (by rw [hL]; exact emb_bound hj)
      ((emb_lt_iff p i j).mpr hij) (by rw [eins_emb hp hi]; omega) (by rw [eins_emb hp hj]; omega)
    rw [eins_emb hp hi, eins_emb hp hj] at this
    exact ⟨by omega, fun g hg => by simp at hg⟩
  · rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, hti, htj, hte, htc, hec⟩
    apply h3
    refine ⟨emb p i, emb p e, emb p j, emb p c, by rw [hL]; exact emb_bound hi,
      by rw [hL]; exact emb_bound he, by rw [hL]; exact emb_bound hj,
      by rw [hL]; exact emb_bound hc, (emb_lt_iff p _ _).mpr hie, (emb_lt_iff p _ _).mpr hej,
      (emb_lt_iff p _ _).mpr hjc, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eins_emb hp hi, eins_emb hp he, eins_emb hp hj, eins_emb hp hc] <;> omega

lemma ec_exposed_single {q : ℕ} {τ : List ℕ} {p : ℕ} :
    Exposed q τ {p} ↔ Exposed q τ ∅ ∧ NS q τ p := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun i j hi hj hij hti htj => ⟨(h2 i j hi hj hij hti htj).1, by simp⟩, h3⟩, ?_⟩
    intro i j hi hj hip hpj hti htj
    have hij : i < j := by omega
    exact (h2 i j hi hj hij hti htj).2 p (Finset.mem_singleton_self p) ⟨hip, hpj⟩
  · rintro ⟨⟨h1, h2, h3⟩, hns⟩
    refine ⟨h1, fun i j hi hj hij hti htj => ⟨(h2 i j hi hj hij hti htj).1, ?_⟩, h3⟩
    intro g hg ⟨hig, hgj⟩
    rw [Finset.mem_singleton] at hg
    subst hg
    exact hns i j hi hj hig hgj hti htj

lemma NS_zero (q : ℕ) (τ : List ℕ) : NS q τ 0 := fun _ _ _ _ h => absurd h (by omega)

lemma NS_len (q : ℕ) (τ : List ℕ) : NS q τ τ.length := fun _ j _ hj _ h => absurd hj (by omega)

lemma ec_split_iff {q : ℕ} {τ : List ℕ} {p : ℕ} (hp : p ≤ τ.length) :
    SplitMin q (eins τ p) ↔ ¬ NS q τ p := by
  have hL := eins_length hp
  have h0 := eins_eq hp
  constructor
  · rintro ⟨i, j, k, hi, hj, hk, hij, hjk, hj0, hti, htk⟩ hns
    have hjp : j = p := by
      by_contra hne
      obtain ⟨j', hj', rfl⟩ := emb_surj hp (by omega : j < τ.length + 1) hne
      rw [eins_emb hp hj'] at hj0
      omega
    subst hjp
    have hip : i ≠ j := by omega
    have hkp : k ≠ j := by omega
    obtain ⟨i', hi', rfl⟩ := emb_surj hp (by omega : i < τ.length + 1) hip
    obtain ⟨k', hk', rfl⟩ := emb_surj hp (by omega : k < τ.length + 1) hkp
    rw [eins_emb hp hi'] at hti
    rw [eins_emb hp hk'] at htk
    have a1 : i' < j := emb_lt_p.mp hij
    have a2 : j ≤ k' := by
      by_contra hh
      have := emb_lt_p.mpr (show k' < j by omega)
      omega
    exact hns i' k' hi' hk' a1 a2 (by omega) (by omega)
  · intro hns
    simp only [NS, not_forall] at hns
    obtain ⟨i, k, hi, hk, hip, hpk, hti, htk, -⟩ := hns
    refine ⟨emb p i, p, emb p k, by rw [hL]; exact emb_bound hi, by omega,
      by rw [hL]; exact emb_bound hk, emb_lt_p.mpr hip, ?_, h0, ?_, ?_⟩
    · unfold emb; rw [if_neg (by omega)]; omega
    · rw [eins_emb hp hi]; omega
    · rw [eins_emb hp hk]; omega

lemma ec_inC_eins_zero (τ : List ℕ) : InC (eins τ 0) ↔ InC τ := by
  have : eins τ 0 = 0 :: τ.map (· + 1) := by simp [eins]
  rw [this, inC_cons_iff (by simp), inC_map (fun a b h => by simp; omega)]

lemma ec_inC_eins_len (τ : List ℕ) : InC (eins τ τ.length) ↔ InC τ := by
  have : eins τ τ.length = τ.map (· + 1) ++ [0] := by simp [eins]
  rw [this, inC_append_iff (by simp), inC_map (fun a b h => by simp; omega)]

lemma mwAux_single_ge (p sh : ℕ) (l : List ℕ) (i c : ℕ) (h : p ≤ i) :
    mwAux {p} sh l i c = l.map (· + sh) ++ [c] := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [mwAux, Finset.mem_singleton]
    rw [if_neg (by omega), ih (i + 1) (by omega)]
    simp

lemma mwAux_single_lt (p sh : ℕ) (l : List ℕ) (i c : ℕ) (h : i < p) (h' : p ≤ i + l.length) :
    mwAux {p} sh l i c =
      (l.take (p - i)).map (· + sh) ++ c :: ((l.drop (p - i)).map (· + sh) ++ [c + 1]) := by
  induction l generalizing i with
  | nil => simp at h'; omega
  | cons x xs ih =>
    simp only [mwAux, Finset.mem_singleton]
    by_cases hp : i + 1 = p
    · rw [if_pos hp, mwAux_single_ge p sh xs (i + 1) (c + 1) (by omega)]
      have : p - i = 0 + 1 := by omega
      rw [this]
      simp
    · rw [if_neg hp, ih (i + 1) (by omega) (by simp at h'; omega)]
      have : p - i = (p - (i + 1)) + 1 := by omega
      rw [this]
      simp

lemma ec_valid_single {τ : List ℕ} {p : ℕ} (hp0 : 0 < p) (hp : p ≤ τ.length) :
    Valid τ {p} ↔ InC (eins τ p) := by
  unfold Valid mword
  rw [Finset.card_singleton, mwAux_single_lt p 2 τ 0 0 hp0 (by omega), Nat.sub_zero]
  let f : ℕ → ℕ := fun x => if x = 0 then 0 else x + 1
  have hf : StrictMono f := by
    intro a b hab; simp only [f]; split_ifs <;> omega
  have : (τ.take p).map (· + 2) ++ 0 :: ((τ.drop p).map (· + 2) ++ [0 + 1]) =
      (eins τ p).map f ++ [1] := by
    simp [eins, f, List.map_map, Function.comp_def]
  rw [this, inC_append_iff (by
    rintro ⟨a, -, b, -, hab, hb⟩; omega), inC_map hf]

lemma ec_perms_len {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.length = n :=
  ((perm_range_iff l).mp (mem_Perms.mp h)).1

lemma eins_perm {n : ℕ} {τ : List ℕ} (hτ : τ ∈ Perms n) (p : ℕ) : eins τ p ∈ Perms (n + 1) := by
  rw [mem_Perms] at hτ ⊢
  unfold eins
  refine List.perm_middle.trans ?_
  rw [← List.map_append, List.take_append_drop, List.range_succ_eq_map]
  exact (hτ.map _).cons 0

lemma ec_eins_inj {n : ℕ} {τ τ' : List ℕ} {p p' : ℕ} (hτ : τ ∈ Perms n) (hτ' : τ' ∈ Perms n)
    (hp : p ≤ n) (hp' : p' ≤ n) (h : eins τ p = eins τ' p') : τ = τ' ∧ p = p' := by
  have hl := ec_perms_len hτ
  have hl' := ec_perms_len hτ'
  have hnd : (eins τ p).Nodup :=
    (mem_Perms.mp (eins_perm hτ p)).nodup_iff.mpr List.nodup_range
  have hL := eins_length (τ := τ) (p := p) (by omega)
  have e1 := eins_eq (τ := τ) (p := p) (by omega)
  have e2 := eins_eq (τ := τ') (p := p') (by omega)
  have hpp : p = p' := by
    have e2' : (eins τ p)[p']'(by omega) = 0 := by simp only [h]; exact e2
    exact (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (e1.trans e2'.symm)
  subst hpp
  refine ⟨List.ext_getElem (by omega) (fun i hi hi' => ?_), rfl⟩
  have a := eins_emb (τ := τ) (p := p) (by omega) hi
  have b := eins_emb (τ := τ') (p := p) (by omega) hi'
  have : (eins τ p)[emb p i]'(by rw [hL]; exact emb_bound hi) =
      (eins τ' p)[emb p i]'(by rw [eins_length (by omega)]; exact emb_bound hi') := by
    simp only [h]
  omega

lemma ec_eins_surj {n : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms (n + 1)) :
    ∃ τ p, τ ∈ Perms n ∧ p < n + 1 ∧ eins τ p = ρ := by
  have hpr := mem_Perms.mp hρ
  have hnd : ρ.Nodup := hpr.nodup_iff.mpr List.nodup_range
  have h0 : (0 : ℕ) ∈ ρ := hpr.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h0
  have hA : 0 ∉ A := by
    intro hm
    have := List.nodup_append.mp hnd
    exact this.2.2 0 hm 0 (List.mem_cons_self) rfl
  have hB : 0 ∉ B := by
    have := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp this).1
  have hperm : (A ++ B).Perm ((List.range n).map (· + 1)) := by
    have := (List.perm_middle.symm.trans hpr)
    rw [List.range_succ_eq_map] at this
    exact this.cons_inv
  refine ⟨(A ++ B).map (· - 1), A.length, ?_, ?_, ?_⟩
  · rw [mem_Perms]
    have := hperm.map (· - 1)
    rwa [List.map_map, show ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id by funext x; simp, List.map_id] at this
  · have := hperm.length_eq; simp at this; omega
  · have hpos : ∀ x ∈ A ++ B, x - 1 + 1 = x := by
      intro x hx
      have : x ≠ 0 := by rintro rfl; rcases List.mem_append.mp hx with h | h <;> contradiction
      omega
    unfold eins
    rw [List.map_append, List.take_left' (by simp), List.drop_left' (by simp), List.map_map,
      List.map_map]
    congr 1
    · conv_rhs => rw [← List.map_id A]
      exact List.map_congr_left (fun x hx => hpos x (List.mem_append_left _ hx))
    · congr 1
      conv_rhs => rw [← List.map_id B]
      exact List.map_congr_left (fun x hx => hpos x (List.mem_append_right _ hx))

lemma ec_card_eins (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((Perms n ×ˢ Finset.range (n + 1)).filter (fun x => P (eins x.1 x.2))).card =
      ((Perms (n + 1)).filter P).card := by
  apply Finset.card_bij (fun x _ => eins x.1 x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    exact ⟨eins_perm hx.1.1 _, hx.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    obtain ⟨h1, h2⟩ := ec_eins_inj hx.1.1 hy.1.1 (by omega) (by omega) hxy
    exact Prod.ext h1 h2
  · intro ρ hρ
    simp only [Finset.mem_filter] at hρ
    obtain ⟨τ, p, hτ, hp, rfl⟩ := ec_eins_surj hρ.1
    refine ⟨(τ, p), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hτ, hp⟩, hρ.2⟩

/-! ### Counting -/

lemma ec_mwAux_empty (sh : ℕ) (l : List ℕ) (i c : ℕ) :
    mwAux ∅ sh l i c = l.map (· + sh) ++ [c] := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => simp [mwAux, ih]

lemma ec_valid_empty (σ : List ℕ) : Valid σ ∅ ↔ InC σ := by
  unfold Valid mword
  rw [ec_mwAux_empty, Finset.card_empty, inC_append_iff (by simp),
    inC_map (fun a b h => by simp; omega)]

lemma ec_Sf0 (q b : ℕ) (hb : 0 < b) :
    Sf 0 q b = ((Perms b).filter (fun l => InC l ∧ Exposed q l ∅)).card := by
  unfold Sf Suf Cuts
  rw [Finset.powersetCard_zero]
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -, h4⟩ := hx
    rw [h2] at h3 h4
    exact ⟨h1, (ec_valid_empty _).mp h3, (ec_expo_iff h1 _).mp h4⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx hy
    exact Prod.ext hxy (hx.1.1.2.trans hy.1.1.2.symm)
  · intro σ hσ
    simp only [Finset.mem_filter] at hσ
    refine ⟨(σ, ∅), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨⟨⟨hσ.1, trivial⟩, (ec_valid_empty _).mpr hσ.2.1⟩, hb, (ec_expo_iff hσ.1 _).mpr hσ.2.2⟩

lemma ec_Sf1 (q b : ℕ) (hb : 0 < b) :
    Sf 1 q b = ((Perms b ×ˢ Finset.Ioo 0 b).filter
      (fun x => Valid x.1 {x.2} ∧ Exposed q x.1 {x.2})).card := by
  unfold Sf Suf Cuts
  symm
  apply Finset.card_bij (fun x _ => (x.1, ({x.2} : Finset ℕ)))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    refine ⟨⟨⟨h1, ?_⟩, h3⟩, hb, (ec_expo_iff h1 _).mpr h4⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.singleton_subset_iff.mpr h2, Finset.card_singleton _⟩
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hxy
    exact Prod.ext hxy.1 hxy.2
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hS
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, -, h5⟩ := hS
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h3
    refine ⟨(S.1, g), ?_, by rw [← hg]⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    rw [hg] at h2 h4 h5
    exact ⟨⟨h1, Finset.singleton_subset_iff.mp h2⟩, h4, (ec_expo_iff h1 _).mp h5⟩

lemma ec_card_prod_sum {α : Type*} (s : Finset α) (n : ℕ) (P : α → ℕ → Prop)
    [∀ a p, Decidable (P a p)] :
    ((s ×ˢ Finset.range (n + 1)).filter (fun x => P x.1 x.2)).card =
      ∑ p ∈ Finset.range (n + 1), (s.filter (fun a => P a p)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.card_filter]

lemma ec_card_prod_sum' {α : Type*} (s : Finset α) (n : ℕ) (P : α → ℕ → Prop)
    [∀ a p, Decidable (P a p)] :
    ((s ×ˢ Finset.Ioo 0 n).filter (fun x => P x.1 x.2)).card =
      ∑ p ∈ Finset.Ioo 0 n, (s.filter (fun a => P a p)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.card_filter]

lemma ec_sum_range_split (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Finset.range (n + 1), f p = f 0 + ∑ p ∈ Finset.Ioo 0 n, f p + f n := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_left_eq_Ioo]

section decomp

variable (q n : ℕ)

/-- words with minimum at `p` -/
noncomputable def FF (p : ℕ) : ℕ :=
  ((Perms n).filter (fun τ => InC (eins τ p) ∧ Exposed q (eins τ p) ∅)).card

noncomputable def AA (p : ℕ) : ℕ :=
  ((Perms n).filter (fun τ => InC (eins τ p) ∧ Exposed q τ ∅ ∧ NS q τ p)).card

noncomputable def GG (p : ℕ) : ℕ :=
  ((Perms n).filter (fun τ => InC (eins τ p) ∧ q ≤ expo (eins τ p) ∅ ∧
    SplitMin q (eins τ p))).card

lemma ec_FF_sum (hn : 0 < n + 1) : Sf 0 q (n + 1) = ∑ p ∈ Finset.range (n + 1), FF q n p := by
  rw [ec_Sf0 q (n + 1) hn, ← ec_card_eins n (fun l => InC l ∧ Exposed q l ∅),
    ec_card_prod_sum (Perms n) n (fun τ p => InC (eins τ p) ∧ Exposed q (eins τ p) ∅)]
  rfl

lemma ec_GG_sum (hq : q ≤ n) : Wq q (n + 1) = ∑ p ∈ Finset.range (n + 1), GG q n p := by
  unfold Wq
  rw [if_neg (by omega), add_zero,
    ← ec_card_eins n (fun l => InC l ∧ q ≤ expo l ∅ ∧ SplitMin q l),
    ec_card_prod_sum (Perms n) n (fun τ p => InC (eins τ p) ∧ q ≤ expo (eins τ p) ∅ ∧
      SplitMin q (eins τ p))]
  rfl

lemma ec_FF_split (hq : q ≤ n) (p : ℕ) (hp : p ≤ n) : FF q n p = AA q n p + GG q n p := by
  unfold FF AA GG
  rw [← Finset.card_filter_add_card_filter_not (fun τ => NS q τ p),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro τ hτ
    have hl := ec_perms_len hτ
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, ec_exposed_of_eins (by omega) (by omega) h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, ec_exposed_eins_of (by omega) (by omega) h3 h2⟩, h3⟩
  · congr 1
    apply Finset.filter_congr
    intro τ hτ
    have hl := ec_perms_len hτ
    rw [ec_expo_iff (eins_perm hτ p), ec_split_iff (by omega)]
    tauto

lemma ec_AA_zero : AA q n 0 = ((Perms n).filter (fun l => InC l ∧ Exposed q l ∅)).card := by
  unfold AA
  congr 1
  apply Finset.filter_congr
  intro τ _
  rw [ec_inC_eins_zero]
  have := NS_zero q τ
  tauto

lemma ec_AA_last : AA q n n = ((Perms n).filter (fun l => InC l ∧ Exposed q l ∅)).card := by
  unfold AA
  congr 1
  apply Finset.filter_congr
  intro τ hτ
  have hl := ec_perms_len hτ
  subst hl
  rw [ec_inC_eins_len]
  have := NS_len q τ
  tauto

lemma ec_AA_mid (hn : 0 < n) : ∑ p ∈ Finset.Ioo 0 n, AA q n p = Sf 1 q n := by
  rw [ec_Sf1 q n hn, ec_card_prod_sum' (Perms n) n
    (fun τ p => Valid τ {p} ∧ Exposed q τ {p})]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_Ioo] at hp
  unfold AA
  congr 1
  apply Finset.filter_congr
  intro τ hτ
  have hl := ec_perms_len hτ
  rw [ec_valid_single hp.1 (by omega), ec_exposed_single]

lemma ec_decomp_le (hq : q ≤ n) (hn : 1 ≤ n) :
    Sf 0 q (n + 1) = 2 * Sf 0 q n + Sf 1 q n + Wq q (n + 1) := by
  rw [ec_FF_sum q n (by omega), ec_GG_sum q n hq, Finset.sum_congr rfl
    (fun p hp => ec_FF_split q n hq p (by rw [Finset.mem_range] at hp; omega)),
    Finset.sum_add_distrib, ec_sum_range_split _ n hn, ec_AA_zero, ec_AA_last,
    ec_AA_mid q n (by omega), ← ec_Sf0 q n (by omega)]
  ring

end decomp

/-! ### Large `q` -/

lemma ec_Sf_big (e q b : ℕ) (h : b < q) : Sf e q b = 0 := by
  unfold Sf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨_, hq⟩
  simp only [Suf, Finset.mem_filter, Finset.mem_product] at hx
  have h1 := ec_perms_len hx.1.1
  have h2 : expo x.1 x.2 ≤ x.1.length := Nat.findGreatest_le _
  omega

lemma ec_exposed_full {m : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms m) (h : Exposed m ρ ∅) :
    ρ = List.range m := by
  have hl := ec_perms_len hρ
  have hs : ρ.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr
    (fun i j hi hj hij => (h.2.1 i j hi hj hij (by omega) (by omega)).1)
  exact (mem_Perms.mp hρ).eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (by omega)) hs
    List.pairwise_lt_range

lemma ec_range_inC (m : ℕ) : InC (List.range m) := by
  have key : ∀ pat : List ℕ, (∃ (h0 : 0 < pat.length) (h1 : 1 < pat.length), pat[1] < pat[0]) →
      ¬ Occ pat (List.range m) := by
    rintro pat ⟨h0, h1, hlt⟩ ⟨s, hs, ho⟩
    have hp := (List.pairwise_lt_range (n := m)).sublist hs
    have a := ho.lt (i := 1) (j := 0) h1 h0 hlt
    have b := List.pairwise_iff_getElem.mp hp 0 1 (by rw [ho.1]; omega) (by rw [ho.1]; omega)
      (by omega)
    omega
  exact ⟨key P1 ⟨by simp [P1], by simp [P1], by simp [P1]⟩,
    key P2 ⟨by simp [P2], by simp [P2], by simp [P2]⟩⟩

lemma ec_range_exposed (m : ℕ) : Exposed m (List.range m) ∅ := by
  refine ⟨by simp, fun i j hi hj hij _ _ => ⟨by simp; exact hij, by simp⟩, ?_⟩
  rintro ⟨i, e, j, c, hi, he, hj, hc, -, -, -, -, -, hte, -⟩
  simp at hte

lemma ec_range_perm (m : ℕ) : List.range m ∈ Perms m := mem_Perms.mpr (List.Perm.refl _)

lemma ec_decomp_big (q n : ℕ) (h : n < q) : Sf 0 q (n + 1) = Wq q (n + 1) := by
  have hW : ((Perms (n + 1)).filter (fun l => InC l ∧ q ≤ expo l ∅ ∧ SplitMin q l)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ρ hρ ⟨-, hq, i, j, k, hi, hj, hk, hij, -, hj0, -⟩
    have hl := ec_perms_len hρ
    have hE := (ec_expo_iff hρ ∅).mp hq
    have := (hE.2.1 i j hi hj hij (by omega) (by omega)).1
    omega
  unfold Wq
  rw [hW, Finset.card_empty, zero_add, ec_Sf0 q (n + 1) (by omega)]
  split_ifs with hq
  · subst hq
    rw [Finset.card_eq_one]
    refine ⟨List.range (n + 1), Finset.ext (fun ρ => ?_)⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hρ, -, hE⟩; exact ec_exposed_full hρ hE
    · rintro rfl; exact ⟨ec_range_perm _, ec_range_inC _, ec_range_exposed _⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ρ hρ ⟨-, hE⟩
    have := hE.1
    have hl := ec_perms_len hρ
    omega

theorem ec_decomp' (q n : ℕ) (hq : 1 ≤ q) :
    Sf 0 q (n + 1) = 2 * Sf 0 q n + Sf 1 q n + Wq q (n + 1) := by
  by_cases h : q ≤ n
  · exact ec_decomp_le q n h (by omega)
  · rw [ec_decomp_big q n (by omega), ec_Sf_big 0 q n (by omega), ec_Sf_big 1 q n (by omega)]
    ring

end A022558H3


-- ===== H3J_A =====

/-! Generic list tools for `Work/H3_joins.lean`. -/

namespace A022558H3

open A022558C Classical

/-! ### Generic list tools -/

lemma sameOrd_map' {f : ℕ → ℕ} {s t : List ℕ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, (f x < f y ↔ x < y)) :
    SameOrd (s.map f) t ↔ SameOrd s t := by
  unfold SameOrd
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i j hi hj hi' hj' => ?_⟩
    have := h2 i j (by simpa using hi) (by simpa using hj) hi' hj'
    simp only [List.getElem_map] at this
    rwa [hf _ (List.getElem_mem _) _ (List.getElem_mem _)] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i j hi hj hi' hj' => ?_⟩
    have := h2 i j (by simpa using hi) (by simpa using hj) hi' hj'
    simp only [List.getElem_map]
    rwa [hf _ (List.getElem_mem _) _ (List.getElem_mem _)]

lemma occ_map' {f : ℕ → ℕ} {pat l : List ℕ}
    (hf : ∀ x ∈ l, ∀ y ∈ l, (f x < f y ↔ x < y)) :
    Occ pat (l.map f) ↔ Occ pat l := by
  constructor
  · rintro ⟨s, hs, ho⟩
    obtain ⟨s', hs', rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨s', hs', (sameOrd_map' (fun x hx y hy => hf x (hs'.subset hx) y (hs'.subset hy))).mp ho⟩
  · rintro ⟨s, hs, ho⟩
    exact ⟨s.map f, hs.map f,
      (sameOrd_map' (fun x hx y hy => hf x (hs.subset hx) y (hs.subset hy))).mpr ho⟩

lemma inC_map' {f : ℕ → ℕ} {l : List ℕ}
    (hf : ∀ x ∈ l, ∀ y ∈ l, (f x < f y ↔ x < y)) : InC (l.map f) ↔ InC l := by
  unfold InC; rw [occ_map' hf, occ_map' hf]

lemma occ_P1_iff {l : List ℕ} :
    Occ P1 l ↔ ∃ a b c d, [a, b, c, d].Sublist l ∧ b < a ∧ a < d ∧ d < c := by
  constructor
  · rintro ⟨s, hs, ho⟩
    have hlen := ho.1
    simp only [P1, List.length_cons, List.length_nil] at hlen
    match s, hs, ho, hlen with
    | [a, b, c, d], hs, ho, _ =>
      refine ⟨a, b, c, d, hs, ?_, ?_, ?_⟩
      · have := ho.lt (i := 1) (j := 0) (by simp [P1]) (by simp [P1]) (by simp [P1]); simpa using this
      · have := ho.lt (i := 0) (j := 3) (by simp [P1]) (by simp [P1]) (by simp [P1]); simpa using this
      · have := ho.lt (i := 3) (j := 2) (by simp [P1]) (by simp [P1]) (by simp [P1]); simpa using this
  · rintro ⟨a, b, c, d, hs, h1, h2, h3⟩
    refine ⟨[a, b, c, d], hs, by simp [P1], fun i j hi hj _ _ => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [P1] <;> omega

lemma occ_P2_iff {l : List ℕ} :
    Occ P2 l ↔ ∃ a b c d e f, [a, b, c, d, e, f].Sublist l ∧
      b < d ∧ d < f ∧ f < a ∧ a < c ∧ c < e := by
  constructor
  · rintro ⟨s, hs, ho⟩
    have hlen := ho.1
    simp only [P2, List.length_cons, List.length_nil] at hlen
    match s, hs, ho, hlen with
    | [a, b, c, d, e, f], hs, ho, _ =>
      refine ⟨a, b, c, d, e, f, hs, ?_, ?_, ?_, ?_, ?_⟩
      · have := ho.lt (i := 1) (j := 3) (by simp [P2]) (by simp [P2]) (by simp [P2]); simpa using this
      · have := ho.lt (i := 3) (j := 5) (by simp [P2]) (by simp [P2]) (by simp [P2]); simpa using this
      · have := ho.lt (i := 5) (j := 0) (by simp [P2]) (by simp [P2]) (by simp [P2]); simpa using this
      · have := ho.lt (i := 0) (j := 2) (by simp [P2]) (by simp [P2]) (by simp [P2]); simpa using this
      · have := ho.lt (i := 2) (j := 4) (by simp [P2]) (by simp [P2]) (by simp [P2]); simpa using this
  · rintro ⟨a, b, c, d, e, f, hs, h1, h2, h3, h4, h5⟩
    refine ⟨[a, b, c, d, e, f], hs, by simp [P2], fun i j hi hj _ _ => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [P2] <;> omega

lemma inC_iff {l : List ℕ} : InC l ↔
    (¬ ∃ a b c d, [a, b, c, d].Sublist l ∧ b < a ∧ a < d ∧ d < c) ∧
    (¬ ∃ a b c d e f, [a, b, c, d, e, f].Sublist l ∧
      b < d ∧ d < f ∧ f < a ∧ a < c ∧ c < e) := by
  unfold InC; rw [occ_P1_iff, occ_P2_iff]

/-- sublists starting with a given letter -/
lemma cons_sublist_idx {y : ℕ} {L l : List ℕ} :
    (y :: L).Sublist l ↔ ∃ i, ∃ hi : i < l.length, l[i] = y ∧ L.Sublist (l.drop (i + 1)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    constructor
    · intro h
      rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
      · obtain ⟨i, hi, h1, h2⟩ := ih.mp h
        exact ⟨i + 1, by simp; omega, by simpa using h1, by simpa using h2⟩
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨0, by simp, rfl, by simpa using h⟩
    · rintro ⟨i, hi, h1, h2⟩
      rcases i with _ | i
      · simp only [List.getElem_cons_zero] at h1
        subst h1
        exact h2.cons_cons _
      · simp only [List.getElem_cons_succ] at h1
        exact (ih.mpr ⟨i, by simp at hi; omega, h1, by simpa using h2⟩).cons _

lemma pair_sublist {y z : ℕ} {l : List ℕ} :
    [y, z].Sublist l ↔ ∃ i j, ∃ (hi : i < l.length) (hj : j < l.length),
      i < j ∧ l[i] = y ∧ l[j] = z := by
  rw [cons_sublist_idx]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [List.singleton_sublist, List.mem_iff_getElem] at h2
    obtain ⟨j, hj, h3⟩ := h2
    simp only [List.getElem_drop, List.length_drop] at h3 hj
    exact ⟨i, i + 1 + j, hi, by omega, by omega, h1, h3⟩
  · rintro ⟨i, j, hi, hj, hij, h1, h2⟩
    refine ⟨i, hi, h1, ?_⟩
    rw [List.singleton_sublist, List.mem_iff_getElem]
    exact ⟨j - (i + 1), by simp; omega, by simp only [List.getElem_drop]; rw [← h2]; congr 1; omega⟩

lemma quad_sublist {y e z c : ℕ} {l : List ℕ} :
    [y, e, z, c].Sublist l ↔ ∃ i1 i2 i3 i4, ∃ (h1 : i1 < l.length) (h2 : i2 < l.length)
      (h3 : i3 < l.length) (h4 : i4 < l.length),
      i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ l[i1] = y ∧ l[i2] = e ∧ l[i3] = z ∧ l[i4] = c := by
  constructor
  · intro h
    obtain ⟨i1, h1, hy, h⟩ := cons_sublist_idx.mp h
    obtain ⟨i2, h2, he, h⟩ := cons_sublist_idx.mp h
    obtain ⟨i3, h3, hz, h⟩ := cons_sublist_idx.mp h
    rw [List.singleton_sublist, List.mem_iff_getElem] at h
    obtain ⟨i4, h4, hc⟩ := h
    have k2 : i2 < l.length - (i1 + 1) := by simpa using h2
    have k3 : i3 < l.length - (i1 + 1 + i2 + 1) := by
      have := h3; simp only [List.drop_drop, List.length_drop] at this; omega
    have k4 : i4 < l.length - (i1 + 1 + i2 + 1 + i3 + 1) := by
      have := h4; simp only [List.drop_drop, List.length_drop] at this; omega
    simp only [List.drop_drop, List.getElem_drop] at he hz hc
    exact ⟨i1, i1 + 1 + i2, i1 + 1 + (i2 + 1) + i3, i1 + 1 + (i2 + 1) + (i3 + 1) + i4,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hy, he, hz, hc⟩
  · rintro ⟨i1, i2, i3, i4, h1, h2, h3, h4, h12, h23, h34, hy, he, hz, hc⟩
    subst hy he hz hc
    have key : ∀ (L : List ℕ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
        (l[j] :: L).Sublist (l.drop (j)) → (l[i] :: l[j] :: L).Sublist (l.drop i) := by
      intro L i j hi hj hij hs
      rw [cons_sublist_idx]
      refine ⟨0, by simp; omega, by simp, ?_⟩
      rw [List.drop_drop]
      have : l.drop j = (l.drop (i + 1)).drop (j - (i + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this] at hs
      rw [show i + (0 + 1) = i + 1 by omega]
      exact hs.trans (List.drop_sublist _ _)
    have h4' : [l[i4]].Sublist (l.drop i4) := by
      rw [List.singleton_sublist, List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp⟩
    have := key _ i1 i2 h1 h2 h12 (key _ i2 i3 h2 h3 h23 (key _ i3 i4 h3 h4 h34 h4'))
    exact this.trans (List.drop_sublist _ _)

end A022558H3


-- ===== H3_joins =====

/-! Proof of `joins_card` (PDF Lemma 1, gluing of marked words). -/


namespace A022558H3

open A022558C Classical

/-! ### Structure of `mwAux` -/

/-- number of markers emitted by `mwAux` before the final one -/
def nm (C : Finset ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: xs, i => (if i + 1 ∈ C then 1 else 0) + nm C xs (i + 1)

lemma mwAux_cons_pos {C : Finset ℕ} {sh x : ℕ} {xs : List ℕ} {i c : ℕ} (h : i + 1 ∈ C) :
    mwAux C sh (x :: xs) i c = (x + sh) :: c :: mwAux C sh xs (i + 1) (c + 1) := by
  simp [mwAux, h]

lemma mwAux_cons_neg {C : Finset ℕ} {sh x : ℕ} {xs : List ℕ} {i c : ℕ} (h : i + 1 ∉ C) :
    mwAux C sh (x :: xs) i c = (x + sh) :: mwAux C sh xs (i + 1) c := by
  simp [mwAux, h]

lemma nm_cons_pos {C : Finset ℕ} {x : ℕ} {xs : List ℕ} {i : ℕ} (h : i + 1 ∈ C) :
    nm C (x :: xs) i = nm C xs (i + 1) + 1 := by
  simp [nm, h]; omega

lemma nm_cons_neg {C : Finset ℕ} {x : ℕ} {xs : List ℕ} {i : ℕ} (h : i + 1 ∉ C) :
    nm C (x :: xs) i = nm C xs (i + 1) := by
  simp [nm, h]

lemma jn_mwAux_split (C : Finset ℕ) (sh : ℕ) (l : List ℕ) (i c : ℕ) :
    ∃ B, mwAux C sh l i c = B ++ [c + nm C l i] ∧
      ∀ m ∈ B, (∃ x ∈ l, m = x + sh) ∨ (c ≤ m ∧ m < c + nm C l i) := by
  induction l generalizing i c with
  | nil => exact ⟨[], by simp [mwAux, nm], by simp⟩
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · obtain ⟨B, hB, hm⟩ := ih (i + 1) (c + 1)
      refine ⟨(x + sh) :: c :: B, ?_, ?_⟩
      · rw [mwAux_cons_pos h, hB, nm_cons_pos h]
        simp only [List.cons_append, List.cons.injEq, List.append_cancel_left_eq,
          List.cons.injEq, and_true, true_and]
        omega
      · intro m hm'
        simp only [List.mem_cons] at hm'
        rw [nm_cons_pos h]
        rcases hm' with rfl | rfl | hm'
        · left; exact ⟨x, by simp, rfl⟩
        · right; omega
        · rcases hm m hm' with ⟨y, hy, rfl⟩ | ⟨h1, h2⟩
          · left; exact ⟨y, by simp [hy], rfl⟩
          · right; omega
    · obtain ⟨B, hB, hm⟩ := ih (i + 1) c
      refine ⟨(x + sh) :: B, ?_, ?_⟩
      · rw [mwAux_cons_neg h, hB, nm_cons_neg h]
        simp
      · intro m hm'
        simp only [List.mem_cons] at hm'
        rw [nm_cons_neg h]
        rcases hm' with rfl | hm'
        · left; exact ⟨x, by simp, rfl⟩
        · rcases hm m hm' with ⟨y, hy, rfl⟩ | ⟨h1, h2⟩
          · left; exact ⟨y, by simp [hy], rfl⟩
          · right; omega

lemma mwAux_ne_nil (C : Finset ℕ) (sh : ℕ) (l : List ℕ) (i c : ℕ) : mwAux C sh l i c ≠ [] := by
  obtain ⟨B, hB, -⟩ := jn_mwAux_split C sh l i c
  rw [hB]; simp

lemma mwAux_append (C : Finset ℕ) (sh : ℕ) (l1 l2 : List ℕ) (i c : ℕ) :
    mwAux C sh (l1 ++ l2) i c =
      (mwAux C sh l1 i c).dropLast ++ mwAux C sh l2 (i + l1.length) (c + nm C l1 i) := by
  induction l1 generalizing i c with
  | nil => simp [mwAux, nm]
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · rw [List.cons_append, mwAux_cons_pos h, mwAux_cons_pos h, ih, nm_cons_pos h,
        List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil
        (mwAux_ne_nil _ _ _ _ _)]
      simp only [List.cons_append, List.length_cons]
      rw [show i + 1 + xs.length = i + (xs.length + 1) by omega,
        show c + 1 + nm C xs (i + 1) = c + (nm C xs (i + 1) + 1) by omega]
    · rw [List.cons_append, mwAux_cons_neg h, mwAux_cons_neg h, ih, nm_cons_neg h,
        List.dropLast_cons_of_ne_nil (mwAux_ne_nil _ _ _ _ _)]
      simp only [List.cons_append, List.length_cons]
      rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

lemma mwAux_congr {C C' : Finset ℕ} {sh : ℕ} {l : List ℕ} {i i' c : ℕ}
    (h : ∀ t, 0 < t → t ≤ l.length → (i + t ∈ C ↔ i' + t ∈ C')) :
    mwAux C sh l i c = mwAux C' sh l i' c := by
  induction l generalizing i i' c with
  | nil => simp [mwAux]
  | cons x xs ih =>
    have h1 := h 1 (by omega) (by simp)
    have h' : ∀ t, 0 < t → t ≤ xs.length → (i + 1 + t ∈ C ↔ i' + 1 + t ∈ C') := by
      intro t ht1 ht2
      have := h (t + 1) (by omega) (by simp; omega)
      rwa [show i + (t + 1) = i + 1 + t by omega, show i' + (t + 1) = i' + 1 + t by omega] at this
    by_cases hc : i + 1 ∈ C
    · rw [mwAux_cons_pos hc, mwAux_cons_pos (h1.mp hc), ih h']
    · rw [mwAux_cons_neg hc, mwAux_cons_neg (fun hh => hc (h1.mpr hh)), ih h']

lemma nm_congr {C C' : Finset ℕ} {l : List ℕ} {i i' : ℕ}
    (h : ∀ t, 0 < t → t ≤ l.length → (i + t ∈ C ↔ i' + t ∈ C')) :
    nm C l i = nm C' l i' := by
  induction l generalizing i i' with
  | nil => simp [nm]
  | cons x xs ih =>
    have h1 := h 1 (by omega) (by simp)
    have h' : ∀ t, 0 < t → t ≤ xs.length → (i + 1 + t ∈ C ↔ i' + 1 + t ∈ C') := by
      intro t ht1 ht2
      have := h (t + 1) (by omega) (by simp; omega)
      rwa [show i + (t + 1) = i + 1 + t by omega, show i' + (t + 1) = i' + 1 + t by omega] at this
    by_cases hc : i + 1 ∈ C
    · rw [nm_cons_pos hc, nm_cons_pos (h1.mp hc), ih h']
    · rw [nm_cons_neg hc, nm_cons_neg (fun hh => hc (h1.mpr hh)), ih h']

lemma mwAux_map {C : Finset ℕ} {sh sh' : ℕ} {f φ : ℕ → ℕ} {l : List ℕ} {i c c' : ℕ}
    (hx : ∀ x ∈ l, φ (x + sh) = f x + sh') (hm : ∀ k ≤ nm C l i, φ (c + k) = c' + k) :
    (mwAux C sh l i c).map φ = mwAux C sh' (l.map f) i c' := by
  induction l generalizing i c c' with
  | nil =>
    have := hm 0 (by simp [nm])
    simp only [Nat.add_zero] at this
    simp [mwAux, this]
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · rw [List.map_cons, mwAux_cons_pos h, mwAux_cons_pos h]
      have h0 := hm 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [List.map_cons, List.map_cons, hx x (by simp), h0]
      rw [ih (fun y hy => hx y (by simp [hy])) (fun k hk => by
        have := hm (k + 1) (by rw [nm_cons_pos h]; omega)
        rwa [show c + (k + 1) = c + 1 + k by omega, show c' + (k + 1) = c' + 1 + k by omega]
          at this)]
    · rw [List.map_cons, mwAux_cons_neg h, mwAux_cons_neg h, List.map_cons, hx x (by simp)]
      rw [ih (fun y hy => hx y (by simp [hy])) (fun k hk => hm k (by rw [nm_cons_neg h]; omega))]

lemma mwAux_last {C C' : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c : ℕ} (hl : l ≠ [])
    (hC : ∀ t, 0 < t → t < l.length → (i + t ∈ C ↔ i + t ∈ C'))
    (h : i + l.length ∈ C) (h' : i + l.length ∉ C') :
    mwAux C sh l i c = mwAux C' sh l i c ++ [c + nm C l i] := by
  induction l generalizing i c with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · simp only [List.length_cons, List.length_nil] at h h'
      rw [mwAux_cons_pos h, mwAux_cons_neg h', nm_cons_pos h]
      simp [mwAux, nm]
    · have h1 := hC 1 (by omega) (by simp)
      have hC' : ∀ t, 0 < t → t < (y :: ys).length →
          (i + 1 + t ∈ C ↔ i + 1 + t ∈ C') := by
        intro t ht1 ht2
        have := hC (t + 1) (by omega) (by simp at ht2 ⊢; omega)
        rwa [show i + (t + 1) = i + 1 + t by omega] at this
      have hh : i + 1 + (y :: ys).length ∈ C := by
        simp only [List.length_cons] at h ⊢; rwa [show i + 1 + (ys.length + 1) =
          i + (ys.length + 1 + 1) by omega]
      have hh' : i + 1 + (y :: ys).length ∉ C' := by
        simp only [List.length_cons] at h' ⊢; rwa [show i + 1 + (ys.length + 1) =
          i + (ys.length + 1 + 1) by omega]
      by_cases hc : i + 1 ∈ C
      · rw [mwAux_cons_pos hc, mwAux_cons_pos (h1.mp hc), ih (by simp) hC' hh hh',
          nm_cons_pos hc]
        simp only [List.cons_append]
        rw [show c + 1 + nm C (y :: ys) (i + 1) = c + (nm C (y :: ys) (i + 1) + 1) by omega]
      · rw [mwAux_cons_neg hc, mwAux_cons_neg (fun hh => hc (h1.mpr hh)), ih (by simp) hC' hh hh',
          nm_cons_neg hc]
        simp

lemma nm_eq_card (C : Finset ℕ) (l : List ℕ) (i : ℕ) :
    nm C l i = (C.filter (fun t => i < t ∧ t ≤ i + l.length)).card := by
  induction l generalizing i with
  | nil =>
    simp only [nm, List.length_nil, Nat.add_zero]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; omega
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · rw [nm_cons_pos h, ih]
      have : C.filter (fun t => i < t ∧ t ≤ i + (x :: xs).length) =
          insert (i + 1) (C.filter (fun t => i + 1 < t ∧ t ≤ i + 1 + xs.length)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, List.length_cons]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases ht : t = i + 1
          · left; exact ht
          · right; exact ⟨h1, by omega, by omega⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨h, by omega, by omega⟩
          · exact ⟨h1, by omega, by omega⟩
      rw [this, Finset.card_insert_of_notMem]
      simp
    · rw [nm_cons_neg h, ih]
      congr 1
      ext t; simp only [Finset.mem_filter, List.length_cons]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, by omega⟩
        by_contra hh
        have : t = i + 1 := by omega
        exact h (this ▸ h1)

lemma mem_mwAux_of_mem {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c x : ℕ} (hx : x ∈ l) :
    x + sh ∈ mwAux C sh l i c := by
  induction l generalizing i c with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    by_cases h : i + 1 ∈ C
    · rw [mwAux_cons_pos h]
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))
    · rw [mwAux_cons_neg h]
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih hx)

lemma high_of_mem_mwAux {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c m : ℕ}
    (hm : m ∈ mwAux C sh l i c) (hs : sh ≤ m) (hc : c + nm C l i < sh) :
    ∃ j, ∃ hj : j < l.length, m = l[j] + sh := by
  obtain ⟨B, hB, hmem⟩ := jn_mwAux_split C sh l i c
  rw [hB, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · rcases hmem m hm with ⟨x, hx, rfl⟩ | ⟨_, h2⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨j, hj, rfl⟩
    · omega
  · omega

lemma mwAux_filter {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c : ℕ} (hc : c + nm C l i < sh) :
    (mwAux C sh l i c).filter (fun m => sh ≤ m) = l.map (· + sh) := by
  induction l generalizing i c with
  | nil => simp [mwAux, nm] at hc ⊢; omega
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · rw [nm_cons_pos h] at hc
      rw [mwAux_cons_pos h, List.filter_cons, List.filter_cons, ih (by omega)]
      simp; omega
    · rw [nm_cons_neg h] at hc
      rw [mwAux_cons_neg h, List.filter_cons, ih (by omega)]
      simp

/-- a marker followed by a high letter -/
lemma marker_high {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c e z : ℕ}
    (hs : [e, z].Sublist (mwAux C sh l i c)) (he : e < sh) (hz : sh ≤ z)
    (hc : c + nm C l i < sh) :
    ∃ t j, ∃ hj : j < l.length, 0 < t ∧ t ≤ j ∧ i + t ∈ C ∧ z = l[j] + sh := by
  induction l generalizing i c with
  | nil => simp [mwAux] at hs
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · rw [nm_cons_pos h] at hc
      rw [mwAux_cons_pos h] at hs
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
      · rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
        · obtain ⟨t, j, hj, h1, h2, h3, h4⟩ := ih hs (by omega)
          exact ⟨t + 1, j + 1, by simp; omega, by omega, by omega,
            by rwa [show i + (t + 1) = i + 1 + t by omega], by simpa using h4⟩
        · simp only [List.cons.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rw [List.singleton_sublist] at hs
          obtain ⟨j, hj, rfl⟩ := high_of_mem_mwAux hs hz (by omega)
          exact ⟨1, j + 1, by simp; omega, by omega, by omega, h, by simp⟩
      · simp only [List.cons.injEq] at hr; omega
    · rw [nm_cons_neg h] at hc
      rw [mwAux_cons_neg h] at hs
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
      · obtain ⟨t, j, hj, h1, h2, h3, h4⟩ := ih hs (by omega)
        exact ⟨t + 1, j + 1, by simp; omega, by omega, by omega,
          by rwa [show i + (t + 1) = i + 1 + t by omega], by simpa using h4⟩
      · simp only [List.cons.injEq] at hr; omega

/-- a marker between two high letters -/
lemma high_marker_high {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c y e z : ℕ}
    (hs : [y, e, z].Sublist (mwAux C sh l i c)) (hy : sh ≤ y) (he : e < sh) (hz : sh ≤ z)
    (hc : c + nm C l i < sh) :
    ∃ j1 t j2, ∃ (h1 : j1 < l.length) (h2 : j2 < l.length),
      j1 < t ∧ t ≤ j2 ∧ i + t ∈ C ∧ y = l[j1] + sh ∧ z = l[j2] + sh := by
  induction l generalizing i c with
  | nil => simp [mwAux] at hs
  | cons x xs ih =>
    have hc0 := hc
    by_cases h : i + 1 ∈ C
    · rw [nm_cons_pos h] at hc
      have hs0 := hs
      rw [mwAux_cons_pos h] at hs
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
      · rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
        · obtain ⟨j1, t, j2, h1, h2, h3, h4, h5, h6, h7⟩ := ih hs (by omega)
          exact ⟨j1 + 1, t + 1, j2 + 1, by simp; omega, by simp; omega, by omega, by omega,
            by rwa [show i + (t + 1) = i + 1 + t by omega], by simpa using h6, by simpa using h7⟩
        · simp only [List.cons.injEq] at hr; omega
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hs' : [e, z].Sublist (mwAux C sh (x :: xs) i c) := by
          rw [mwAux_cons_pos h]; exact hs.cons _
        obtain ⟨t, j, hj, h1, h2, h3, h4⟩ := marker_high hs' he hz hc0
        exact ⟨0, t, j, by simp, hj, h1, h2, h3, by simp, h4⟩
    · rw [nm_cons_neg h] at hc
      rw [mwAux_cons_neg h] at hs
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
      · obtain ⟨j1, t, j2, h1, h2, h3, h4, h5, h6, h7⟩ := ih hs (by omega)
        exact ⟨j1 + 1, t + 1, j2 + 1, by simp; omega, by simp; omega, by omega, by omega,
          by rwa [show i + (t + 1) = i + 1 + t by omega], by simpa using h6, by simpa using h7⟩
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hs' : [e, z].Sublist (mwAux C sh (x :: xs) i c) := by
          rw [mwAux_cons_neg h]; exact hs.trans (List.sublist_cons_self _ _)
        obtain ⟨t, j, hj, h1, h2, h3, h4⟩ := marker_high hs' he hz hc0
        exact ⟨0, t, j, by simp, hj, h1, h2, h3, by simp, h4⟩

lemma marker_high_rev {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c t j : ℕ} (hj : j < l.length)
    (h1 : 0 < t) (h2 : t ≤ j) (h3 : i + t ∈ C) (hc : c + nm C l i < sh) :
    ∃ e, e < sh ∧ [e, l[j] + sh].Sublist (mwAux C sh l i c) := by
  induction l generalizing i c t j with
  | nil => simp at hj
  | cons x xs ih =>
    rcases j with _ | j
    · omega
    by_cases h : i + 1 ∈ C
    · rw [nm_cons_pos h] at hc
      rw [mwAux_cons_pos h]
      rcases Nat.lt_or_ge 1 t with ht | ht
      · obtain ⟨e, he, hs⟩ := ih (c := c + 1) (t := t - 1) (j := j) (by simpa using hj) (by omega) (by omega)
          (by rwa [show i + 1 + (t - 1) = i + t by omega]) (by omega)
        exact ⟨e, he, by simpa using (hs.cons c).cons (x + sh)⟩
      · refine ⟨c, by omega, ?_⟩
        refine List.Sublist.cons _ (List.Sublist.cons_cons _ ?_)
        rw [List.singleton_sublist]
        simpa using mem_mwAux_of_mem (C := C) (sh := sh) (i := i + 1) (c := c + 1)
          (List.getElem_mem (l := xs) (by simpa using hj))
    · rw [nm_cons_neg h] at hc
      rw [mwAux_cons_neg h]
      have ht : 1 < t := by
        rcases Nat.lt_or_ge 1 t with ht | ht
        · exact ht
        · exact absurd (show i + 1 ∈ C by rwa [show t = 1 by omega] at h3) h
      obtain ⟨e, he, hs⟩ := ih (c := c) (t := t - 1) (j := j) (by simpa using hj) (by omega) (by omega)
        (by rwa [show i + 1 + (t - 1) = i + t by omega]) (by omega)
      exact ⟨e, he, by simpa using hs.cons (x + sh)⟩

lemma high_marker_high_rev {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c j1 t j2 : ℕ}
    (hj1 : j1 < l.length) (hj2 : j2 < l.length)
    (h1 : j1 < t) (h2 : t ≤ j2) (h3 : i + t ∈ C) (hc : c + nm C l i < sh) :
    ∃ e, e < sh ∧ [l[j1] + sh, e, l[j2] + sh].Sublist (mwAux C sh l i c) := by
  induction l generalizing i c j1 t j2 with
  | nil => simp at hj1
  | cons x xs ih =>
    rcases j1 with _ | j1
    · obtain ⟨e, he, hs⟩ := marker_high_rev hj2 (by omega) h2 h3 hc
      refine ⟨e, he, ?_⟩
      have hs' : [e, (x :: xs)[j2] + sh].Sublist
          ((mwAux C sh (x :: xs) i c).tail) := by
        by_cases h : i + 1 ∈ C
        · rw [mwAux_cons_pos h] at hs ⊢
          rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
          · exact hs
          · simp only [List.cons.injEq] at hr; omega
        · rw [mwAux_cons_neg h] at hs ⊢
          rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
          · exact hs
          · simp only [List.cons.injEq] at hr; omega
      by_cases h : i + 1 ∈ C
      · rw [mwAux_cons_pos h] at hs' ⊢
        simpa using hs'.cons_cons (x + sh)
      · rw [mwAux_cons_neg h] at hs' ⊢
        simpa using hs'.cons_cons (x + sh)
    · rcases j2 with _ | j2
      · omega
      have hd : ∀ (k : ℕ), (i + 1 + k ∈ C ↔ i + (k + 1) ∈ C) := fun k => by
        rw [show i + 1 + k = i + (k + 1) by omega]
      by_cases h : i + 1 ∈ C
      · rw [nm_cons_pos h] at hc
        rw [mwAux_cons_pos h]
        obtain ⟨e, he, hs⟩ := ih (c := c + 1) (t := t - 1) (j1 := j1) (j2 := j2) (by simpa using hj1)
          (by simpa using hj2) (by omega) (by omega)
          (by rwa [show i + 1 + (t - 1) = i + t by omega]) (by omega)
        exact ⟨e, he, by simpa using (hs.cons c).cons (x + sh)⟩
      · rw [nm_cons_neg h] at hc
        rw [mwAux_cons_neg h]
        obtain ⟨e, he, hs⟩ := ih (c := c) (t := t - 1) (j1 := j1) (j2 := j2) (by simpa using hj1)
          (by simpa using hj2) (by omega) (by omega)
          (by rwa [show i + 1 + (t - 1) = i + t by omega]) (by omega)
        exact ⟨e, he, by simpa using hs.cons (x + sh)⟩

end A022558H3

namespace A022558H3

open A022558C Classical

/-! ### Abstract gluing -/

/-- exposure conditions on a suffix body `Y`: highs are `≥ h`, uppers are `≥ t` -/
def Ex (Y : List ℕ) (h t : ℕ) : Prop :=
  (∀ y z, [y, z].Sublist Y → t ≤ y → t ≤ z → y ≤ z) ∧
  (∀ y e z, [y, e, z].Sublist Y → t ≤ y → t ≤ z → y < z → h ≤ e) ∧
  (∀ y e z c, [y, e, z, c].Sublist Y → t ≤ y → t ≤ z → y < z → h ≤ e → h ≤ c → c < t →
    e < c → False)

section glue

variable {X Y : List ℕ} {g p h0 m0 : ℕ}

lemma sub_R {x : ℕ} {L : List ℕ} (hs : (x :: L).Sublist (g :: (Y ++ [p]))) (hx : x ≠ g) :
    (x :: L).Sublist (Y ++ [p]) := by
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
  · exact hs
  · simp only [List.cons.injEq] at hr; exact absurd hr.1 hx

lemma sub_Yp {L : List ℕ} (hs : L.Sublist (Y ++ [p])) (hL : L.getLast? ≠ some p) :
    L.Sublist Y := by
  rcases sublist_append_single hs with hs | ⟨s', rfl, _⟩
  · exact hs
  · simp at hL

lemma glue_nec (hgp : g < p) (hph : p < h0) (hYm : ∀ y ∈ Y, y < h0 → g < y ∧ y < p)
    (hm0 : h0 ≤ m0) (hm0X : m0 ∈ X) (hYm0 : m0 ∉ Y)
    (hW : InC (X ++ g :: (Y ++ [p]))) :
    InC (Y ++ [p]) ∧ (∀ z ∈ Y, m0 < z → InC (X ++ [g, z, p])) ∧ Ex Y h0 (m0 + 1) := by
  have hW' := inC_iff.mp hW
  have emb : ∀ L, L.Sublist Y → (m0 :: g :: (L ++ [p])).Sublist (X ++ g :: (Y ++ [p])) := by
    intro L h
    have := (List.singleton_sublist.mpr hm0X).append ((h.append (List.Sublist.refl [p])).cons_cons g)
    simpa using this
  have ha : ∀ y z, [y, z].Sublist Y → m0 + 1 ≤ y → m0 + 1 ≤ z → y ≤ z := by
    intro y z h hy hz
    by_contra hlt
    apply hW'.1
    refine ⟨m0, g, y, z, (List.sublist_append_left [m0, g, y, z] [p]).trans (by simpa using emb _ h),
      by omega, by omega, by omega⟩
  refine ⟨inC_of_sublist ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)) hW,
    fun z hz hmz => inC_of_sublist ?_ hW, ha, ?_, ?_⟩
  · refine (List.Sublist.refl X).append (List.Sublist.cons_cons g ?_)
    exact (List.singleton_sublist.mpr hz).append (List.Sublist.refl [p])
  · intro y e z h hy hz hyz
    by_contra hlt
    push Not at hlt
    have he := hYm e (h.subset (by simp)) hlt
    apply hW'.2
    exact ⟨m0, g, y, e, z, p, by simpa using emb _ h, by omega, by omega, by omega, by omega,
      hyz⟩
  · intro y e z c h hy hz hyz he hc hct hec
    have hcm : c ≠ m0 := fun hh => hYm0 (hh ▸ h.subset (by simp))
    apply hW'.2
    refine ⟨m0, g, y, e, z, c, ?_, by omega, by omega, by omega, by omega, hyz⟩
    have := emb _ h
    exact (show [m0, g, y, e, z, c].Sublist (m0 :: g :: ([y, e, z, c] ++ [p])) by simp).trans this

lemma glue_suf (hXm : ∀ x ∈ X, x < h0 → x < g) (hgp : g < p) (hph : p < h0)
    (hYm : ∀ y ∈ Y, y < h0 → g < y ∧ y < p)
    (hXh : ∀ x ∈ X, h0 ≤ x → m0 ≤ x) (hm0 : h0 ≤ m0)
    (hXinc : ∀ x y, [x, y].Sublist X → x < h0 → x < y) (hYm0 : m0 ∉ Y)
    (hP : InC (X ++ [p])) (hS : InC (Y ++ [p]))
    (hT : ∀ z ∈ Y, m0 < z → InC (X ++ [g, z, p])) (hE : Ex Y h0 (m0 + 1)) :
    InC (X ++ g :: (Y ++ [p])) := by
  obtain ⟨ha, hb, hc⟩ := hE
  have hP' := inC_iff.mp hP
  have hS' := inC_iff.mp hS
  have hpY : p ∉ Y := fun hh => by have := hYm p hh hph; omega
  -- elements of the tail
  have hR : ∀ r ∈ g :: (Y ++ [p]), r = g ∨ r ∈ Y ∨ r = p := by
    intro r hr; simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hr; tauto
  have hgtX : ∀ x ∈ X, x < h0 → ∀ r ∈ g :: (Y ++ [p]), x < r := by
    intro x hx hxh r hr
    have := hXm x hx hxh
    rcases hR r hr with rfl | hr | rfl
    · exact this
    · by_cases hrh : r < h0
      · have := (hYm r hr hrh).1; omega
      · omega
    · omega
  have hhigh : ∀ r ∈ g :: (Y ++ [p]), m0 < r → r ∈ Y := by
    intro r hr hmr
    rcases hR r hr with rfl | hr | rfl
    · omega
    · exact hr
    · omega
  -- the first letter, if in `X`, is high when followed by a smaller letter
  have hfirst : ∀ a b, a ∈ X → (b ∈ g :: (Y ++ [p]) ∨ [a, b].Sublist X) → b < a → m0 ≤ a := by
    intro a b ha' hb' hba
    apply hXh a ha'
    by_contra hah
    push Not at hah
    rcases hb' with hb' | hb'
    · have := hgtX a ha' hah b hb'; omega
    · have := hXinc a b hb' hah; omega
  -- a pattern entirely in the tail
  have htail : ∀ x L, (x :: L).Sublist (g :: (Y ++ [p])) → (∃ y ∈ L, y < x) →
      (x :: L).Sublist (Y ++ [p]) := by
    intro x L hs ⟨y, hy, hyx⟩
    apply sub_R hs
    rintro rfl
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs'⟩
    · have hx : x ∈ Y ++ [p] := hs.subset (by simp)
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · by_cases hxh : x < h0
        · have := (hYm x hx hxh).1; omega
        · omega
      · omega
    · simp only [List.cons.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      have hy' : y ∈ Y ++ [p] := hs'.subset hy
      simp only [List.mem_append, List.mem_singleton] at hy'
      rcases hy' with hy' | rfl
      · by_cases hyh : y < h0
        · have := (hYm y hy' hyh).1; omega
        · omega
      · omega
  -- a final upper letter after a high one in the tail
  have hlast : ∀ z c, [z, c].Sublist (g :: (Y ++ [p])) → m0 < z → c < z → c < m0 := by
    intro z c hs hz hcz
    have hs' := sub_R hs (by omega)
    by_cases hcp : c = p
    · omega
    have hs'' := sub_Yp hs' (by simp; omega)
    have hcY : c ∈ Y := hs''.subset (by simp)
    have hcm : c ≠ m0 := fun hh => hYm0 (hh ▸ hcY)
    by_contra hh
    have := ha z c hs'' (by omega) (by omega)
    omega
  refine inC_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hs, h1, h2, h3⟩
    obtain ⟨l1, l2, heq, hl1, hl2⟩ := List.sublist_append_iff.mp hs
    rcases l1 with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l1⟩⟩⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    · subst heq
      exact hS'.1 ⟨a, b, c, d, htail _ _ hl2 ⟨b, by simp, h1⟩, h1, h2, h3⟩
    · obtain ⟨rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp)) (Or.inl (hl2.subset (by simp))) h1
      have hcd : [c, d].Sublist (g :: (Y ++ [p])) := (by simp : [c, d].Sublist [b, c, d]).trans hl2
      have := sub_Yp (sub_R hcd (by omega)) (by simp; omega)
      have := ha c d this (by omega) (by omega)
      omega
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp)) (Or.inr hl1) h1
      have := sub_Yp (sub_R hl2 (by omega)) (by simp; omega)
      have := ha c d this (by omega) (by omega)
      omega
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp))
        (Or.inr ((by simp : [a, b].Sublist [a, b, c]).trans hl1)) h1
      have hdR : d ∈ g :: (Y ++ [p]) := hl2.subset (by simp)
      have hdY := hhigh d hdR (by omega)
      apply (inC_iff.mp (hT d hdY (by omega))).1
      exact ⟨a, b, c, d, by simpa using hl1.append (by simp : [d].Sublist [g, d, p]), h1, h2, h3⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      exact hP'.1 ⟨a, b, c, d, hl1.trans (List.sublist_append_left _ _), h1, h2, h3⟩
    · simp at heq
  · rintro ⟨a, b, y, e, z, c, hs, h1, h2, h3, h4, h5⟩
    obtain ⟨l1, l2, heq, hl1, hl2⟩ := List.sublist_append_iff.mp hs
    rcases l1 with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, l1⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    · subst heq
      exact hS'.2 ⟨a, b, y, e, z, c, htail _ _ hl2 ⟨b, by simp, by omega⟩, h1, h2, h3, h4, h5⟩
    · -- only `a` in `X`
      obtain ⟨rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp)) (Or.inl (hl2.subset (by simp))) (by omega)
      have hq : [y, e, z, c].Sublist (g :: (Y ++ [p])) :=
        (by simp : [y, e, z, c].Sublist [b, y, e, z, c]).trans hl2
      have hq' := sub_R hq (by omega)
      have hyez := sub_Yp ((by simp : [y, e, z].Sublist [y, e, z, c]).trans hq') (by simp; omega)
      have heh := hb y e z hyez (by omega) (by omega) h5
      have hcm := hlast z c ((by simp : [z, c].Sublist [y, e, z, c]).trans hq) (by omega) (by omega)
      have hq'' := sub_Yp hq' (by simp; omega)
      exact hc y e z c hq'' (by omega) (by omega) h5 heh (by omega) (by omega) h2
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp)) (Or.inr hl1) (by omega)
      have hq' := sub_R hl2 (by omega)
      have hyez := sub_Yp ((by simp : [y, e, z].Sublist [y, e, z, c]).trans hq') (by simp; omega)
      have heh := hb y e z hyez (by omega) (by omega) h5
      have hcm := hlast z c ((by simp : [z, c].Sublist [y, e, z, c]).trans hl2) (by omega)
        (by omega)
      have hq'' := sub_Yp hq' (by simp; omega)
      exact hc y e z c hq'' (by omega) (by omega) h5 heh (by omega) (by omega) h2
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp))
        (Or.inr ((by simp : [a, b].Sublist [a, b, y]).trans hl1)) (by omega)
      have hcm := hlast z c ((by simp : [z, c].Sublist [e, z, c]).trans hl2) (by omega) (by omega)
      have hbh : b < h0 := by
        by_contra hh; have := hXh b (hl1.subset (by simp)) (by omega); omega
      have hbg := hXm b (hl1.subset (by simp)) hbh
      have hzY := hhigh z (hl2.subset (by simp)) (by omega)
      apply (inC_iff.mp (hT z hzY (by omega))).2
      exact ⟨a, b, y, g, z, p, by simpa using hl1.append (List.Sublist.refl [g, z, p]),
        hbg, hgp, by omega, h4, h5⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp))
        (Or.inr ((by simp : [a, b].Sublist [a, b, y, e]).trans hl1)) (by omega)
      have hcm := hlast z c hl2 (by omega) (by omega)
      have heh : e < h0 := by
        by_contra hh; have := hXh e (hl1.subset (by simp)) (by omega); omega
      have heg := hXm e (hl1.subset (by simp)) heh
      have hzY := hhigh z (hl2.subset (by simp)) (by omega)
      apply (inC_iff.mp (hT z hzY (by omega))).2
      exact ⟨a, b, y, e, z, p, by simpa using hl1.append (by simp : [z, p].Sublist [g, z, p]),
        h1, by omega, by omega, h4, h5⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      have ham := hfirst a b (hl1.subset (by simp))
        (Or.inr ((by simp : [a, b].Sublist [a, b, y, e, z]).trans hl1)) (by omega)
      have hcR : c ∈ g :: (Y ++ [p]) := hl2.subset (by simp)
      by_cases hcm : m0 < c
      · have hcY := hhigh c hcR hcm
        apply (inC_iff.mp (hT c hcY hcm)).2
        exact ⟨a, b, y, e, z, c, by simpa using hl1.append (by simp : [c].Sublist [g, c, p]),
          h1, h2, h3, h4, h5⟩
      · have hcm' : c < m0 := by
          rcases hR c hcR with rfl | hcY | rfl
          · omega
          · have : c ≠ m0 := fun hh => hYm0 (hh ▸ hcY)
            omega
          · omega
        have heh : e < h0 := by
          by_contra hh; have := hXh e (hl1.subset (by simp)) (by omega); omega
        have heg := hXm e (hl1.subset (by simp)) heh
        apply hP'.2
        exact ⟨a, b, y, e, z, p, by simpa using hl1.append (List.Sublist.refl [p]),
          h1, by omega, by omega, h4, h5⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      exact hP'.2 ⟨a, b, y, e, z, c, hl1.trans (List.sublist_append_left _ _), h1, h2, h3, h4, h5⟩
    · simp at heq

end glue

end A022558H3

namespace A022558H3

open A022558C Classical

/-! ### Exposure in terms of the marked word -/

lemma perm_lt {b : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms b) {x : ℕ} (hx : x ∈ σ) : x < b :=
  ((perm_range_iff σ).mp (mem_Perms.mp hσ)).2.2 x hx

lemma jn_perm_nodup {b : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms b) : σ.Nodup :=
  ((perm_range_iff σ).mp (mem_Perms.mp hσ)).2.1

lemma perm_mem {b : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms b) {x : ℕ} (hx : x < b) : x ∈ σ :=
  (mem_Perms.mp hσ).mem_iff.mpr (List.mem_range.mpr hx)

lemma nm_of_sub {C : Finset ℕ} {l : List ℕ} (hC : C ⊆ Finset.Ioc 0 l.length) :
    nm C l 0 = C.card := by
  rw [nm_eq_card]
  congr 1
  apply Finset.filter_true_of_mem
  intro t ht
  have := Finset.mem_Ioc.mp (hC ht)
  omega

lemma mword_split (σ : List ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.Ioc 0 σ.length) :
    mword σ E = (mword σ E).dropLast ++ [E.card] ∧
    (∀ m ∈ (mword σ E).dropLast, (∃ x ∈ σ, m = x + (E.card + 1)) ∨ m < E.card) := by
  obtain ⟨B, hB, hm⟩ := jn_mwAux_split E (E.card + 1) σ 0 0
  rw [nm_of_sub hE, Nat.zero_add] at hB hm
  have h1 : mword σ E = B ++ [E.card] := hB
  rw [h1, List.dropLast_concat]
  exact ⟨rfl, fun m hm' => by
    rcases hm m hm' with h | h
    · exact Or.inl h
    · exact Or.inr h.2⟩

lemma Ioo_sub_Ioc {E : Finset ℕ} {b : ℕ} (hE : E ⊆ Finset.Ioo 0 b) : E ⊆ Finset.Ioc 0 b :=
  fun x hx => by
    have := Finset.mem_Ioo.mp (hE hx)
    exact Finset.mem_Ioc.mpr ⟨this.1, this.2.le⟩

lemma exposed_iff {σ : List ℕ} {E : Finset ℕ} {q : ℕ} (hσ : σ ∈ Perms σ.length)
    (hE : E ⊆ Finset.Ioo 0 σ.length) (hq : q ≤ σ.length) :
    Exposed q σ E ↔ Ex (mword σ E).dropLast (E.card + 1) (E.card + 1 + (σ.length - q)) := by
  have hE' := Ioo_sub_Ioc hE
  obtain ⟨hmw, -⟩ := mword_split σ E hE'
  set Y0 := (mword σ E).dropLast with hY0
  set h := E.card + 1 with hh
  set b := σ.length with hb
  have hmw' : mwAux E h σ 0 0 = Y0 ++ [E.card] := hmw
  have hnm : 0 + nm E σ 0 < h := by rw [nm_of_sub hE']; omega
  have hfil : Y0.filter (fun m => h ≤ m) = σ.map (· + h) := by
    have := mwAux_filter (C := E) (sh := h) (l := σ) (i := 0) (c := 0) hnm
    rw [hmw', List.filter_append] at this
    simpa [hh] using this
  have hsubH : ∀ L : List ℕ, (∀ x ∈ L, h ≤ x) → (L.Sublist Y0 ↔ L.Sublist (σ.map (· + h))) := by
    intro L hL
    constructor
    · intro hs
      rw [← hfil]
      have := hs.filter (fun m => h ≤ m)
      rwa [List.filter_eq_self.mpr (by simpa using hL)] at this
    · intro hs
      rw [← hfil] at hs
      exact hs.trans (List.filter_sublist)
  have hY0sub : Y0.Sublist (mwAux E h σ 0 0) := by rw [hmw']; exact List.sublist_append_left _ _
  have hnd := jn_perm_nodup hσ
  have hlt : ∀ i (hi : i < σ.length), σ[i] < b := fun i hi => perm_lt hσ (List.getElem_mem hi)
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y z hs hy hz
      have hs' := (hsubH [y, z] (by simp; omega)).mp hs
      obtain ⟨i, j, hi, hj, hij, rfl, rfl⟩ := pair_sublist.mp hs'
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hy hz ⊢
      have := (h1 i j hi hj hij (by omega) (by omega)).1
      omega
    · intro y e z hs hy hz hyz
      by_contra he
      push Not at he
      obtain ⟨j1, t, j2, hj1, hj2, h1', h2', h3', rfl, rfl⟩ :=
        high_marker_high (hs.trans hY0sub) (by omega) he (by omega) hnm
      exact (h1 j1 j2 hj1 hj2 (by omega) (by omega) (by omega)).2 t (by simpa using h3') ⟨h1', h2'⟩
    · intro y e z c hs hy hz hyz he hc hct hec
      have hs' := (hsubH [y, e, z, c] (by simp; omega)).mp hs
      obtain ⟨i1, i2, i3, i4, k1, k2, k3, k4, h12, h23, h34, rfl, rfl, rfl, rfl⟩ :=
        quad_sublist.mp hs'
      simp only [List.length_map] at k1 k2 k3 k4
      simp only [List.getElem_map] at hy hz hyz he hc hct hec
      exact h2 ⟨i1, i2, i3, i4, k1, k2, k3, k4, h12, h23, h34, by omega, by omega, by omega,
        by omega, by omega⟩
  · rintro ⟨ha, hb', hc⟩
    have h1 : ∀ i j (hi : i < σ.length) (hj : j < σ.length), i < j → b ≤ σ[i] + q →
        b ≤ σ[j] + q → σ[i] < σ[j] := by
      intro i j hi hj hij hti htj
      have hle := ha (σ[i] + h) (σ[j] + h) ((hsubH _ (by simp)).mpr
        (pair_sublist.mpr ⟨i, j, by simpa using hi, by simpa using hj, hij, by simp, by simp⟩))
        (by omega) (by omega)
      have hne : σ[i] ≠ σ[j] := fun hh => by have := hnd.getElem_inj_iff.mp hh; omega
      omega
    refine ⟨hq, ?_, ?_⟩
    · intro i j hi hj hij hti htj
      refine ⟨h1 i j hi hj hij hti htj, fun g hg ⟨hig, hgj⟩ => ?_⟩
      obtain ⟨e, he, hs⟩ := high_marker_high_rev (C := E) (sh := h) (i := 0) (c := 0) hi hj hig hgj
        (by simpa using hg) hnm
      rw [hmw'] at hs
      have hs' := sub_Yp hs (by simp; omega)
      have := hb' _ _ _ hs' (by omega) (by omega) (by have := h1 i j hi hj hij hti htj; omega)
      omega
    · rintro ⟨i1, i2, i3, i4, k1, k2, k3, k4, h12, h23, h34, t1, t3, l2, l4, hec⟩
      have h13 := h1 i1 i3 k1 k3 (by omega) t1 t3
      apply hc (σ[i1] + h) (σ[i2] + h) (σ[i3] + h) (σ[i4] + h) ((hsubH _ (by simp)).mpr
        (quad_sublist.mpr ⟨i1, i2, i3, i4, by simpa using k1, by simpa using k2,
          by simpa using k3, by simpa using k4, h12, h23, h34, by simp, by simp, by simp,
          by simp⟩)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

lemma exposed_mono {σ : List ℕ} {E : Finset ℕ} {q q' : ℕ} (h : Exposed q σ E) (hq : q' ≤ q) :
    Exposed q' σ E := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by omega, fun i j hi hj hij hti htj => h1 i j hi hj hij (by omega) (by omega), ?_⟩
  rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, t1, t3, l2, l4, hec⟩
  by_cases he' : σ.length ≤ σ[e] + q
  · have := (h1 i e hi he hie (by omega) he').1; omega
  by_cases hc' : σ.length ≤ σ[c] + q
  · have := (h1 j c hj hc hjc (by omega) hc').1; omega
  exact h2 ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, by omega, by omega, by omega, by omega, hec⟩

lemma exposed_zero {σ : List ℕ} {E : Finset ℕ} (hσ : σ ∈ Perms σ.length) : Exposed 0 σ E := by
  have hlt : ∀ i (hi : i < σ.length), σ[i] < σ.length := fun i hi =>
    perm_lt hσ (List.getElem_mem hi)
  refine ⟨by omega, fun i j hi hj _ hti _ => ?_, ?_⟩
  · have := hlt i hi; omega
  · rintro ⟨i, e, j, c, hi, he, hj, hc, _, _, _, t1, _⟩
    have := hlt i hi; omega

lemma le_expo_iff {σ : List ℕ} {E : Finset ℕ} {q : ℕ} (hσ : σ ∈ Perms σ.length) :
    q ≤ expo σ E ↔ Exposed q σ E := by
  constructor
  · intro hq
    have := Nat.findGreatest_spec (P := fun q => Exposed q σ E) (Nat.zero_le σ.length)
      (exposed_zero hσ)
    exact exposed_mono this hq
  · intro h
    exact Nat.le_findGreatest h.1 h

end A022558H3

namespace A022558H3

open A022558C Classical

/-! ### The marked word of a join -/

lemma mwAux_ge {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c : ℕ} (hc : c < sh) :
    ∀ m ∈ mwAux C sh l i c, c ≤ m := by
  obtain ⟨B, hB, hm⟩ := jn_mwAux_split C sh l i c
  intro m hm'
  rw [hB, List.mem_append, List.mem_singleton] at hm'
  rcases hm' with hm' | rfl
  · rcases hm m hm' with ⟨x, _, rfl⟩ | ⟨h1, _⟩ <;> omega
  · omega

lemma marker_first {C : Finset ℕ} {sh : ℕ} {l : List ℕ} {i c e w : ℕ}
    (hs : [e, w].Sublist (mwAux C sh l i c)) (he : e < sh) (hc : c + nm C l i < sh) : e < w := by
  induction l generalizing i c with
  | nil => simp [mwAux] at hs
  | cons x xs ih =>
    by_cases h : i + 1 ∈ C
    · rw [nm_cons_pos h] at hc
      rw [mwAux_cons_pos h] at hs
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
      · rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
        · exact ih hs (by omega)
        · simp only [List.cons.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          have := mwAux_ge (C := C) (sh := sh) (l := xs) (i := i + 1) (c := e + 1) (by omega) w
            (List.singleton_sublist.mp hs)
          omega
      · simp only [List.cons.injEq] at hr; omega
    · rw [nm_cons_neg h] at hc
      rw [mwAux_cons_neg h] at hs
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, _⟩
      · exact ih hs (by omega)
      · simp only [List.cons.injEq] at hr; omega

/-- a down-closed predicate on `range a` is an initial segment -/
lemma downset_card {P : ℕ → Prop} {a : ℕ} (hP : ∀ x y, x ≤ y → y < a → P y → P x) :
    ∀ x < a, (P x ↔ x < ((Finset.range a).filter P).card) := by
  intro x hx
  constructor
  · intro h
    have : Finset.range (x + 1) ⊆ (Finset.range a).filter P := by
      intro y hy
      rw [Finset.mem_range] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP y x (by omega) hx h⟩
    have := Finset.card_le_card this
    simp at this
    omega
  · intro h
    by_contra hn
    have : (Finset.range a).filter P ⊆ Finset.range x := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      rw [Finset.mem_range]
      by_contra hxy
      exact hn (hP x y (by omega) hy.1 hy.2)
    have := Finset.card_le_card this
    simp at this
    omega

def phiM (d s : ℕ) (f : ℕ → ℕ) (w : ℕ) : ℕ := if w ≤ d then w else f (w - (d + 1)) + s

def chiM (d e s : ℕ) (f : ℕ → ℕ) (w : ℕ) : ℕ := if w ≤ e then w + d + 1 else f (w - (e + 1)) + s

lemma phiM_strictMono {d s : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (hs : d < s) :
    StrictMono (phiM d s f) := by
  intro w w' h
  unfold phiM
  split_ifs with h1 h2 h2
  · exact h
  · omega
  · omega
  · have := hf (show w - (d + 1) < w' - (d + 1) by omega); omega

lemma chiM_strictMono {d e s : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (hs : e + d + 1 < s) :
    StrictMono (chiM d e s f) := by
  intro w w' h
  unfold chiM
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · have := hf (show w - (e + 1) < w' - (e + 1) by omega); omega

/-- the prefix part of a marked word whose cut set agrees with `D ∪ {a}` on `(0, a]` -/
lemma prefix_part {π : List ℕ} {D C : Finset ℕ} {s : ℕ} {f : ℕ → ℕ}
    (hD : D ⊆ Finset.Ioo 0 π.length) (ha : 0 < π.length)
    (hC : ∀ t, 0 < t → t ≤ π.length → (t ∈ C ↔ t ∈ D ∨ t = π.length)) :
    (mwAux C s (π.map f) 0 0).dropLast = (mword π D).map (phiM D.card s f) ∧
      nm C (π.map f) 0 = D.card + 1 := by
  have haD : π.length ∉ D := fun h => by have := Finset.mem_Ioo.mp (hD h); omega
  have hnm : nm C (π.map f) 0 = D.card + 1 := by
    rw [nm_eq_card]
    have : C.filter (fun t => 0 < t ∧ t ≤ 0 + (π.map f).length) = insert π.length D := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, List.length_map, Nat.zero_add]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases (hC t h2 h3).mp h1 with h | h
        · right; exact h
        · left; exact h
      · rintro (rfl | h)
        · exact ⟨(hC _ ha le_rfl).mpr (Or.inr rfl), ha, le_rfl⟩
        · have := Finset.mem_Ioo.mp (hD h)
          exact ⟨(hC t this.1 this.2.le).mpr (Or.inl h), this.1, this.2.le⟩
    rw [this, Finset.card_insert_of_notMem haD]
  refine ⟨?_, hnm⟩
  have hne : π.map f ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; subst h; simp at ha
  have hlast := mwAux_last (C := C) (C' := D) (sh := s) (l := π.map f) (i := 0) (c := 0) hne
    (fun t h1 h2 => by
      simp only [List.length_map] at h2
      rw [Nat.zero_add, hC t h1 h2.le]
      constructor
      · rintro (h | h)
        · exact h
        · omega
      · exact Or.inl)
    (by simpa using (hC _ ha le_rfl).mpr (Or.inr rfl)) (by simpa using haD)
  rw [hlast, List.dropLast_concat]
  have hnmD : nm D π 0 = D.card := nm_of_sub (Ioo_sub_Ioc hD)
  symm
  apply mwAux_map
  · intro x _
    unfold phiM
    rw [if_neg (by omega)]
    congr 2
    omega
  · intro k hk
    unfold phiM
    rw [hnmD] at hk
    rw [if_pos (by omega)]

lemma mem_joinCut {D E : Finset ℕ} {a t : ℕ} :
    t ∈ D ∪ {a} ∪ E.image (· + a) ↔ t ∈ D ∨ t = a ∨ (a < t ∧ t - a ∈ E) := by
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ((h | h) | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases he0 : e = 0
      · subst he0; right; left; omega
      · right; right; exact ⟨by omega, by simpa using he⟩
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨t - a, h2, by omega⟩

lemma card_joinCut {D E : Finset ℕ} {a b : ℕ} (hD : D ⊆ Finset.Ioo 0 a)
    (hE : E ⊆ Finset.Ioo 0 b) : (D ∪ {a} ∪ E.image (· + a)).card = D.card + E.card + 1 := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (add_left_injective a)]
  · simp; omega
  · rw [Finset.disjoint_singleton_right]
    intro h; have := Finset.mem_Ioo.mp (hD h); omega
  · rw [Finset.disjoint_left]
    intro t ht ht'
    rw [Finset.mem_image] at ht'
    obtain ⟨e, he, rfl⟩ := ht'
    have := Finset.mem_Ioo.mp (hE he)
    rcases Finset.mem_union.mp ht with ht | ht
    · have := Finset.mem_Ioo.mp (hD ht); omega
    · rw [Finset.mem_singleton] at ht; omega

/-- decomposition of the marked word of a join -/
lemma mword_join {π σ : List ℕ} {D E : Finset ℕ} {α β : ℕ → ℕ}
    (hD : D ⊆ Finset.Ioo 0 π.length) (ha : 0 < π.length) (hE : E ⊆ Finset.Ioo 0 σ.length) :
    mword (π.map α ++ σ.map β) (D ∪ {π.length} ∪ E.image (· + π.length)) =
      (mword π D).dropLast.map (phiM D.card (D.card + E.card + 2) α) ++
        D.card :: ((mword σ E).dropLast.map (chiM D.card E.card (D.card + E.card + 2) β) ++
          [D.card + E.card + 1]) := by
  set a := π.length
  set C := D ∪ {a} ∪ E.image (· + a)
  set sh := D.card + E.card + 2
  have hcard : C.card + 1 = sh := by rw [card_joinCut hD hE]
  unfold mword
  rw [hcard, mwAux_append]
  obtain ⟨hpre, hnm⟩ := prefix_part (C := C) (s := sh) (f := α) hD ha (fun t h1 h2 => by
    rw [mem_joinCut]
    constructor
    · rintro (h | h | ⟨h3, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · omega
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
  rw [hpre, hnm]
  obtain ⟨hsplitX, -⟩ := mword_split π D (Ioo_sub_Ioc hD)
  obtain ⟨hsplitY, -⟩ := mword_split σ E (Ioo_sub_Ioc hE)
  have hsuf : mwAux C sh (σ.map β) (0 + (π.map α).length) (0 + (D.card + 1)) =
      (mword σ E).map (chiM D.card E.card sh β) := by
    rw [mwAux_congr (C' := E) (i' := 0) (fun t h1 h2 => by
      simp only [List.length_map] at h2
      rw [mem_joinCut]
      constructor
      · rintro (h | h | ⟨_, h4⟩)
        · have := Finset.mem_Ioo.mp (hD h); simp at this; omega
        · simp at h; omega
        · have e1 : π.length + t - a = t := by omega
          simpa [e1] using h4
      · intro h
        right; right
        simp at h ⊢
        have e1 : π.length + t - a = t := by omega
        exact ⟨by omega, by simpa [e1] using h⟩)]
    unfold mword
    symm
    apply mwAux_map
    · intro x _
      unfold chiM
      rw [if_neg (by omega)]
      congr 2
      omega
    · intro k hk
      rw [nm_of_sub (Ioo_sub_Ioc hE)] at hk
      unfold chiM
      rw [if_pos (by omega)]
      omega
  rw [hsuf]
  conv_lhs => rw [hsplitX, hsplitY]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  unfold phiM chiM
  simp only [le_refl, if_true]
  rw [show E.card + D.card + 1 = D.card + E.card + 1 by omega]
  rfl

end A022558H3

namespace A022558H3

open A022558C Classical

/-! ### Validity of a join -/

lemma phiM_hi {d s x : ℕ} {f : ℕ → ℕ} : phiM d s f (x + (d + 1)) = f x + s := by
  unfold phiM; rw [if_neg (by omega), Nat.add_sub_cancel]

lemma phiM_lo {d s w : ℕ} {f : ℕ → ℕ} (h : w ≤ d) : phiM d s f w = w := by
  unfold phiM; rw [if_pos h]

lemma chiM_hi {d e s x : ℕ} {f : ℕ → ℕ} : chiM d e s f (x + (e + 1)) = f x + s := by
  unfold chiM; rw [if_neg (by omega), Nat.add_sub_cancel]

lemma chiM_lo {d e s w : ℕ} {f : ℕ → ℕ} (h : w ≤ e) : chiM d e s f w = w + d + 1 := by
  unfold chiM; rw [if_pos h]

lemma ex_map {Y0 : List ℕ} {χ : ℕ → ℕ} (hχ : StrictMono χ) {h t h' t' : ℕ}
    (hh : ∀ w ∈ Y0, (h ≤ w ↔ h' ≤ χ w)) (ht : ∀ w ∈ Y0, (t ≤ w ↔ t' ≤ χ w)) :
    Ex (Y0.map χ) h' t' ↔ Ex Y0 h t := by
  constructor
  · rintro ⟨A, B, C⟩
    refine ⟨fun y z hs hy hz => ?_, fun y e z hs hy hz hyz => ?_,
      fun y e z c hs hy hz hyz he hc hct hec => ?_⟩
    · exact hχ.le_iff_le.mp (A _ _ (by simpa using hs.map χ)
        ((ht y (hs.subset (by simp))).mp hy) ((ht z (hs.subset (by simp))).mp hz))
    · exact (hh e (hs.subset (by simp))).mpr (B _ _ _ (by simpa using hs.map χ)
        ((ht y (hs.subset (by simp))).mp hy) ((ht z (hs.subset (by simp))).mp hz) (hχ hyz))
    · have hct' : ¬ t' ≤ χ c := fun hh' => by
        have := (ht c (hs.subset (by simp))).mpr hh'; omega
      exact C _ _ _ _ (by simpa using hs.map χ)
        ((ht y (hs.subset (by simp))).mp hy) ((ht z (hs.subset (by simp))).mp hz) (hχ hyz)
        ((hh e (hs.subset (by simp))).mp he) ((hh c (hs.subset (by simp))).mp hc)
        (by omega) (hχ hec)
  · rintro ⟨A, B, C⟩
    refine ⟨fun y z hs hy hz => ?_, fun y e z hs hy hz hyz => ?_,
      fun y e z c hs hy hz hyz he hc hct hec => ?_⟩
    · obtain ⟨L, hL, hLe⟩ := List.sublist_map_iff.mp hs
      rcases L with _ | ⟨y0, _ | ⟨z0, _ | ⟨_, _⟩⟩⟩ <;> simp at hLe
      obtain ⟨rfl, rfl⟩ := hLe
      exact hχ.monotone (A _ _ hL ((ht y0 (hL.subset (by simp))).mpr hy)
        ((ht z0 (hL.subset (by simp))).mpr hz))
    · obtain ⟨L, hL, hLe⟩ := List.sublist_map_iff.mp hs
      rcases L with _ | ⟨y0, _ | ⟨e0, _ | ⟨z0, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hLe
      obtain ⟨rfl, rfl, rfl⟩ := hLe
      exact (hh e0 (hL.subset (by simp))).mp (B _ _ _ hL ((ht y0 (hL.subset (by simp))).mpr hy)
        ((ht z0 (hL.subset (by simp))).mpr hz) (hχ.lt_iff_lt.mp hyz))
    · obtain ⟨L, hL, hLe⟩ := List.sublist_map_iff.mp hs
      rcases L with _ | ⟨y0, _ | ⟨e0, _ | ⟨z0, _ | ⟨c0, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hLe
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hLe
      have hct' : ¬ t ≤ c0 := fun hh' => by
        have := (ht c0 (hL.subset (by simp))).mp hh'; omega
      exact C _ _ _ _ hL ((ht y0 (hL.subset (by simp))).mpr hy)
        ((ht z0 (hL.subset (by simp))).mpr hz) (hχ.lt_iff_lt.mp hyz)
        ((hh e0 (hL.subset (by simp))).mpr he) ((hh c0 (hL.subset (by simp))).mpr hc)
        (by omega) (hχ.lt_iff_lt.mp hec)

/-- the map interleaving a single new letter in slot `v` -/
def gam (α : ℕ → ℕ) (v B y : ℕ) : ℕ := if y < v then α y else if y = v then B else α (y - 1)

def psiM (d p s : ℕ) (g : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w ≤ d then w else if w = d + 1 then p else g (w - (d + 2)) + s

lemma gam_bump {α : ℕ → ℕ} {v B x : ℕ} :
    gam α v B (if v ≤ x then x + 1 else x) = α x := by
  unfold gam
  by_cases h : v ≤ x
  · rw [if_pos h, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  · rw [if_neg h, if_pos (by omega)]

lemma gam_mono {α : ℕ → ℕ} (hα : StrictMono α) {v B a : ℕ}
    (hbelow : ∀ x < a, x < v → α x < B) (habove : ∀ x < a, v ≤ x → B < α x)
    {y y' : ℕ} (h : y < y') (hy' : y' ≤ a) : gam α v B y < gam α v B y' := by
  unfold gam
  split_ifs <;> first
    | exact hα (by omega)
    | exact hbelow _ (by omega) (by omega)
    | exact habove _ (by omega) (by omega)
    | omega

lemma slot_iff {π : List ℕ} {D : Finset ℕ} {α : ℕ → ℕ} {B dE v : ℕ}
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (ha : 0 < π.length)
    (hα : StrictMono α) (hva : v ≤ π.length)
    (hbelow : ∀ x < π.length, x < v → α x < B) (habove : ∀ x < π.length, v ≤ x → B < α x) :
    InC ((mword π D).dropLast.map (phiM D.card (D.card + dE + 2) α) ++
        [D.card, B + (D.card + dE + 2), D.card + dE + 1]) ↔
      Valid (π.map (fun x => if v ≤ x then x + 1 else x) ++ [v]) (insert π.length D) := by
  obtain ⟨hsplit, hX0⟩ := mword_split π D (Ioo_sub_Ioc hD)
  set a := π.length
  set d := D.card
  set s := d + dE + 2
  set bump := fun x => if v ≤ x then x + 1 else x
  have haD : a ∉ D := fun h => by have := Finset.mem_Ioo.mp (hD h); omega
  have hcard : (insert a D).card = d + 1 := Finset.card_insert_of_notMem haD
  set X0 := (mword π D).dropLast
  -- compute the test word
  have hT : mword (π.map bump ++ [v]) (insert a D) =
      X0.map (phiM d (d + 2) bump) ++ [d, v + (d + 2), d + 1] := by
    unfold mword
    rw [hcard, mwAux_append]
    obtain ⟨hpre, hnm⟩ := prefix_part (C := insert a D) (s := d + 2) (f := bump) hD ha
      (fun t h1 h2 => by rw [Finset.mem_insert]; tauto)
    rw [hpre, hnm]
    have : mwAux (insert a D) (d + 1 + 1) [v] (0 + (π.map bump).length) (0 + (d + 1)) =
        [v + (d + 2), d + 1] := by
      rw [mwAux_cons_neg (by
        rw [Finset.mem_insert]; simp only [List.length_map]
        rintro (h | h)
        · omega
        · have := Finset.mem_Ioo.mp (hD h); omega)]
      simp [mwAux]
    rw [this]
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.map_singleton, phiM_lo le_rfl]
    simp; rfl
  unfold Valid
  rw [hT]
  set ψ := psiM d (d + dE + 1) s (gam α v B)
  have hψ : ∀ w w', w < w' → w' ≤ a + d + 2 → ψ w < ψ w' := by
    intro w w' h hw'
    simp only [ψ, psiM]
    by_cases h1 : w' ≤ d
    · rw [if_pos h1, if_pos (by omega)]; exact h
    rw [if_neg h1]
    by_cases h2 : w' = d + 1
    · rw [if_pos h2, if_pos (by omega)]; omega
    rw [if_neg h2]
    by_cases h3 : w ≤ d
    · rw [if_pos h3]; omega
    rw [if_neg h3]
    by_cases h4 : w = d + 1
    · rw [if_pos h4]; omega
    rw [if_neg h4]
    have := gam_mono hα hbelow habove (show w - (d + 2) < w' - (d + 2) by omega)
      (show w' - (d + 2) ≤ a by omega)
    omega
  have hbound : ∀ w ∈ X0.map (phiM d (d + 2) bump) ++ [d, v + (d + 2), d + 1], w ≤ a + d + 2 := by
    intro w hw
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨m, hm, rfl⟩ | rfl | rfl | rfl
    · rcases hX0 m hm with ⟨x, hx, rfl⟩ | hm'
      · rw [phiM_hi]
        have := perm_lt hπ hx
        simp only [bump]; split_ifs <;> omega
      · rw [phiM_lo (by omega)]; omega
    all_goals omega
  have hmap : (X0.map (phiM d (d + 2) bump) ++ [d, v + (d + 2), d + 1]).map ψ =
      X0.map (phiM d s α) ++ [d, B + s, d + dE + 1] := by
    rw [List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro m hm
      rcases hX0 m hm with ⟨x, hx, rfl⟩ | hm'
      · simp only [Function.comp, phiM_hi, ψ, psiM]
        rw [if_neg (by omega), if_neg (by omega),
          show bump x + (d + 2) - (d + 2) = bump x by omega]
        simp only [bump]; rw [gam_bump]
      · simp only [Function.comp, ψ, psiM]
        rw [phiM_lo (by omega), phiM_lo (by omega), if_pos (by omega)]
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, ψ, psiM, gam, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  rw [← hmap, inC_map' (f := ψ) (fun x hx y hy => by
    constructor
    · intro hlt
      by_contra hle
      rcases Nat.lt_or_ge y x with h | h
      · have := hψ y x h (hbound x hx); omega
      · have : x = y := by omega
        subst this; omega
    · intro hlt; exact hψ x y hlt (hbound y hy))]

end A022558H3

namespace A022558H3

open A022558C Classical

/-- slot of the suffix value `u`: number of prefix values below it -/
noncomputable def slotOf (α β : ℕ → ℕ) (a u : ℕ) : ℕ :=
  ((Finset.range a).filter (fun x => α x < β u)).card

/-- number of suffix values above the prefix minimum -/
noncomputable def qOf (α β : ℕ → ℕ) (b : ℕ) : ℕ :=
  ((Finset.range b).filter (fun u => α 0 < β u)).card

lemma slotOf_spec {α β : ℕ → ℕ} (hα : StrictMono α) {a u : ℕ} :
    ∀ x < a, (α x < β u ↔ x < slotOf α β a u) := by
  intro x hx
  unfold slotOf
  convert downset_card (P := fun x => α x < β u) (a := a)
    (fun x y hxy _ h => lt_of_le_of_lt (hα.monotone hxy) h) x hx

lemma qOf_spec {α β : ℕ → ℕ} (hβ : StrictMono β) {b : ℕ} :
    ∀ u < b, (α 0 < β u ↔ b - qOf α β b ≤ u) := by
  intro u hu
  have h : ¬ α 0 < β u ↔ u < ((Finset.range b).filter (fun u => ¬ α 0 < β u)).card := by
    convert downset_card (P := fun u => ¬ α 0 < β u) (a := b)
      (fun x y hxy _ h => fun h' => h (lt_of_lt_of_le h' (hβ.monotone hxy))) u hu
  have hc : ((Finset.range b).filter (fun u => α 0 < β u)).card +
      ((Finset.range b).filter (fun u => ¬ α 0 < β u)).card = b := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range b) (fun u => α 0 < β u)
    simpa using this
  unfold qOf
  constructor
  · intro h1; by_contra h2; exact (h.mpr (by omega)) h1
  · intro h1; by_contra h2; have := h.mp h2; omega

theorem valid_join_iff {π σ : List ℕ} {D E : Finset ℕ} {α β : ℕ → ℕ}
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length) (hS : Valid σ E)
    (hα : StrictMono α) (hβ : StrictMono β)
    (hαβ : ∀ x < π.length, ∀ u < σ.length, α x ≠ β u) :
    Valid (π.map α ++ σ.map β) (D ∪ {π.length} ∪ E.image (· + π.length)) ↔
      Exposed (qOf α β σ.length) σ E ∧ ∀ u < σ.length, α 0 < β u →
        Valid (π.map (fun x => if slotOf α β π.length u ≤ x then x + 1 else x) ++
          [slotOf α β π.length u]) (insert π.length D) := by
  obtain ⟨hsX, hX0⟩ := mword_split π D (Ioo_sub_Ioc hD)
  obtain ⟨hsY, hY0⟩ := mword_split σ E (Ioo_sub_Ioc hE)
  unfold Valid
  rw [mword_join hD ha hE]
  set a := π.length
  set b := σ.length
  set d := D.card
  set dE := E.card
  set sh := d + dE + 2
  set X0 := (mword π D).dropLast
  set Y0 := (mword σ E).dropLast
  set φ := phiM d sh α
  set χ := chiM d dE sh β
  have hφ : StrictMono φ := phiM_strictMono hα (by omega)
  have hχ : StrictMono χ := chiM_strictMono hβ (by omega)
  have hXel : ∀ x ∈ X0.map φ, x < d ∨ ∃ y < a, x = α y + sh := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    rcases hX0 m hm with ⟨y, hy, rfl⟩ | hm'
    · right; exact ⟨y, perm_lt hπ hy, phiM_hi⟩
    · left; rw [show φ m = m from phiM_lo (by omega)]; exact hm'
  have hYel : ∀ y ∈ Y0.map χ, (∃ m < dE, y = m + d + 1) ∨ ∃ u < b, y = β u + sh := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    rcases hY0 m hm with ⟨u, hu, rfl⟩ | hm'
    · right; exact ⟨u, perm_lt hσ hu, chiM_hi⟩
    · left; exact ⟨m, hm', chiM_lo (by omega)⟩
  have hXm : ∀ x ∈ X0.map φ, x < sh → x < d := by
    intro x hx hxs
    rcases hXel x hx with h | ⟨y, _, rfl⟩
    · exact h
    · omega
  have hYm : ∀ y ∈ Y0.map χ, y < sh → d < y ∧ y < d + dE + 1 := by
    intro y hy hys
    rcases hYel y hy with ⟨m, hm, rfl⟩ | ⟨u, _, rfl⟩
    · omega
    · omega
  have hXh : ∀ x ∈ X0.map φ, sh ≤ x → α 0 + sh ≤ x := by
    intro x hx hxs
    rcases hXel x hx with h | ⟨y, _, rfl⟩
    · omega
    · have := hα.monotone (Nat.zero_le y); omega
  have hm0X : α 0 + sh ∈ X0.map φ := by
    have h0 : (0 : ℕ) ∈ π := perm_mem hπ ha
    have hmem : 0 + (d + 1) ∈ mword π D := mem_mwAux_of_mem h0
    rw [hsX, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hmem
    · have := List.mem_map_of_mem (f := φ) hmem
      rwa [show φ (0 + (d + 1)) = α 0 + sh from phiM_hi] at this
    · omega
  have hXinc : ∀ x y, [x, y].Sublist (X0.map φ) → x < sh → x < y := by
    intro x y hs hxs
    obtain ⟨L, hL, hLe⟩ := List.sublist_map_iff.mp hs
    rcases L with _ | ⟨x0, _ | ⟨y0, _ | ⟨_, _⟩⟩⟩ <;> simp at hLe
    obtain ⟨rfl, rfl⟩ := hLe
    have hx0 : x0 ≤ d := by
      by_contra hh
      have : φ x0 = α (x0 - (d + 1)) + sh := by
        simp only [φ, phiM]; rw [if_neg hh]
      omega
    have hL' : [x0, y0].Sublist (mwAux D (d + 1) π 0 0) := by
      have : (mwAux D (d + 1) π 0 0) = X0 ++ [d] := hsX
      rw [this]; exact hL.trans (List.sublist_append_left _ _)
    exact hφ (marker_first hL' (by omega) (by rw [nm_of_sub (Ioo_sub_Ioc hD)]; omega))
  have hYm0 : α 0 + sh ∉ Y0.map χ := by
    intro hh
    rcases hYel _ hh with ⟨m, hm, h⟩ | ⟨u, hu, h⟩
    · omega
    · exact hαβ 0 ha u hu (by omega)
  -- validity of the prefix part
  have hP' : InC (X0.map φ ++ [d + dE + 1]) := by
    set φ2 := fun w => if w = d then d + dE + 1 else φ w
    have hφ2 : StrictMono φ2 := by
      intro w w' h
      simp only [φ2, φ, phiM]
      split_ifs <;> first | omega | exact Nat.add_lt_add_right (hα (by omega)) _
    have : (mword π D).map φ2 = X0.map φ ++ [d + dE + 1] := by
      rw [hsX, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro m hm
        have : m ≠ d := by
          rcases hX0 m hm with ⟨y, _, rfl⟩ | h <;> omega
        simp only [φ2]; rw [if_neg this]
      · simp [φ2]
    rw [← this, inC_map hφ2]; exact hP
  have hS' : InC (Y0.map χ ++ [d + dE + 1]) := by
    have : (mword σ E).map χ = Y0.map χ ++ [d + dE + 1] := by
      rw [hsY, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      simp only [χ]; rw [chiM_lo le_rfl]; omega
    rw [← this, inC_map hχ]; exact hS
  have key : InC (X0.map φ ++ d :: (Y0.map χ ++ [d + dE + 1])) ↔
      (∀ z ∈ Y0.map χ, α 0 + sh < z → InC (X0.map φ ++ [d, z, d + dE + 1])) ∧
        Ex (Y0.map χ) sh (α 0 + sh + 1) := by
    constructor
    · intro hW
      obtain ⟨_, h2, h3⟩ := glue_nec (by omega) (by omega) hYm (by omega) hm0X hYm0 hW
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact glue_suf hXm (by omega) (by omega) hYm hXh (by omega) hXinc hYm0 hP' hS' h2 h3
  rw [key]
  have hqb : qOf α β b ≤ b := by
    unfold qOf
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hEx : Ex (Y0.map χ) sh (α 0 + sh + 1) ↔ Exposed (qOf α β b) σ E := by
    rw [exposed_iff hσ hE hqb]
    show Ex _ _ _ ↔ Ex _ (dE + 1) (dE + 1 + (b - qOf α β b))
    apply ex_map hχ
    · intro w hw
      rcases hY0 w hw with ⟨u, _, rfl⟩ | h
      · simp only [χ]; rw [chiM_hi]; omega
      · simp only [χ]; rw [chiM_lo (by omega)]; omega
    · intro w hw
      rcases hY0 w hw with ⟨u, hu, rfl⟩ | h
      · simp only [χ]; rw [chiM_hi]
        have := qOf_spec (α := α) hβ u (perm_lt hσ hu)
        constructor
        · intro h1; have := this.mpr (by omega); omega
        · intro h1; have := this.mp (by omega); omega
      · simp only [χ]; rw [chiM_lo (by omega)]; omega
  rw [hEx, and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro H u hu hαu
    set v := slotOf α β a u
    have hsp := slotOf_spec (β := β) (u := u) hα (a := a)
    have hz : β u + sh ∈ Y0.map χ := by
      have hmem : u + (dE + 1) ∈ mword σ E := mem_mwAux_of_mem (perm_mem hσ hu)
      rw [hsY, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · have := List.mem_map_of_mem (f := χ) hmem
        rwa [show χ (u + (dE + 1)) = β u + sh from chiM_hi] at this
      · omega
    have := H _ hz (by omega)
    refine (slot_iff hπ hD ha hα (v := v) (B := β u) (dE := dE)
      (by unfold v slotOf; exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le)
      (fun x hx hxv => (hsp x hx).mpr hxv)
      (fun x hx hvx => lt_of_le_of_ne (not_lt.mp (fun h => by have := (hsp x hx).mp h; omega))
        (fun h => hαβ x hx u hu h.symm))).mp this
  · intro H z hz hmz
    rcases hYel z hz with ⟨m, hm, rfl⟩ | ⟨u, hu, rfl⟩
    · omega
    have hαu : α 0 < β u := by omega
    have hsp := slotOf_spec (β := β) (u := u) hα (a := a)
    exact (slot_iff hπ hD ha hα (v := slotOf α β a u) (B := β u) (dE := dE)
      (by unfold slotOf; exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le)
      (fun x hx hxv => (hsp x hx).mpr hxv)
      (fun x hx hvx => lt_of_le_of_ne (not_lt.mp (fun h => by have := (hsp x hx).mp h; omega))
        (fun h => hαβ x hx u hu h.symm))).mpr (H u hu hαu)

end A022558H3

namespace A022558H3

open A022558C Classical

/-! ### Interleavings -/

def alF (F : ℕ → ℕ) (x : ℕ) : ℕ := x + F x

noncomputable def beF (F : ℕ → ℕ) (a u : ℕ) : ℕ :=
  u + ((Finset.range a).filter (fun x => F x ≤ u)).card

lemma alF_strictMono {F : ℕ → ℕ} (hF : Monotone F) : StrictMono (alF F) := fun x y h => by
  unfold alF; have := hF h.le; omega

lemma beF_strictMono {F : ℕ → ℕ} {a : ℕ} : StrictMono (beF F a) := fun u u' h => by
  unfold beF
  have : ((Finset.range a).filter (fun x => F x ≤ u)) ⊆
      ((Finset.range a).filter (fun x => F x ≤ u')) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  have := Finset.card_le_card this
  omega

lemma beF_bounds {F : ℕ → ℕ} (hF : Monotone F) {a x u : ℕ} (hx : x < a) :
    (F x ≤ u → x + 1 ≤ ((Finset.range a).filter (fun y => F y ≤ u)).card) ∧
    (u < F x → ((Finset.range a).filter (fun y => F y ≤ u)).card ≤ x) := by
  constructor
  · intro h
    have : Finset.range (x + 1) ⊆ (Finset.range a).filter (fun y => F y ≤ u) := by
      intro y hy
      simp only [Finset.mem_range] at hy
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans (hF (by omega)) h⟩
    simpa using Finset.card_le_card this
  · intro h
    have : (Finset.range a).filter (fun y => F y ≤ u) ⊆ Finset.range x := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
      by_contra hh
      have := hF (show x ≤ y by omega)
      omega
    simpa using Finset.card_le_card this

lemma alF_lt_beF {F : ℕ → ℕ} (hF : Monotone F) {a x u : ℕ} (hx : x < a) :
    alF F x < beF F a u ↔ F x ≤ u := by
  have := beF_bounds hF (u := u) hx
  unfold alF beF
  constructor
  · intro h; by_contra hh; have := this.2 (by omega); omega
  · intro h; have := this.1 h; omega

lemma alF_ne_beF {F : ℕ → ℕ} (hF : Monotone F) {a x u : ℕ} (hx : x < a) :
    alF F x ≠ beF F a u := by
  have := beF_bounds hF (u := u) hx
  unfold alF beF
  intro h
  by_cases h' : F x ≤ u
  · have := this.1 h'; omega
  · have := this.2 (by omega); omega

/-! ### Standardization -/

lemma range_countP_lt (a y : ℕ) :
    (List.range a).countP (fun x => decide (x < y)) = min a y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> omega

lemma filter_lt_len {π : List ℕ} {a y : ℕ} (hπ : π ∈ Perms a) (hy : y ≤ a) :
    (π.filter (fun x => decide (x < y))).length = y := by
  rw [← List.countP_eq_length_filter, (mem_Perms.mp hπ).countP_eq, range_countP_lt]
  omega

lemma std_map {π : List ℕ} {a : ℕ} (hπ : π ∈ Perms a) {α : ℕ → ℕ} (hα : StrictMono α) :
    std (π.map α) = π := by
  unfold std
  rw [List.map_map]
  conv_rhs => rw [← List.map_id π]
  apply List.map_congr_left
  intro y hy
  simp only [Function.comp, id]
  rw [List.filter_map, List.length_map]
  have : (π.filter ((fun z => decide (z < α y)) ∘ α)) = π.filter (fun z => decide (z < y)) := by
    apply List.filter_congr
    intro z _
    simp [hα.lt_iff_lt]
  rw [this]
  exact filter_lt_len hπ (perm_lt hπ hy).le

lemma countP_lt_lt {l : List ℕ} {x x' : ℕ} (h : x < x') (hx : x ∈ l) :
    l.countP (fun z => decide (z < x)) < l.countP (fun z => decide (z < x')) := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    have hmono : zs.countP (fun z => decide (z < x)) ≤ zs.countP (fun z => decide (z < x')) :=
      List.countP_mono_left (fun w _ hw => by simp at hw ⊢; omega)
    simp only [List.countP_cons, decide_eq_true_eq]
    rcases List.mem_cons.mp hx with rfl | hx
    · split_ifs <;> omega
    · have := ih hx
      split_ifs <;> omega

lemma std_inv {l π : List ℕ} {B : ℕ} (hnd : l.Nodup) (hstd : std l = π)
    (hπ : π ∈ Perms l.length) (hB : ∀ y ∈ l, y < B) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ l = π.map α := by
  have hlen : π.length = l.length := by rw [← hstd]; simp [std]
  have hπnd := jn_perm_nodup hπ
  have hidx : ∀ y, y < l.length → π.idxOf y < l.length := fun y hy => by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem (perm_mem hπ hy)
  have hval : ∀ y (hy : y < l.length), π[π.idxOf y]'(by rw [hlen]; exact hidx y hy) = y :=
    fun y hy => List.getElem_idxOf _
  have key : ∀ i (hi : i < l.length),
      (l.filter (fun z => decide (z < l[i]))).length = π[i]'(by rw [hlen]; exact hi) := by
    intro i hi
    subst hstd
    simp [std]
  refine ⟨fun y => if h : y < l.length then l[π.idxOf y]'(hidx y h) else B + y, ?_, ?_⟩
  · intro y y' hyy'
    simp only
    by_cases h1 : y < l.length
    · rw [dif_pos h1]
      by_cases h2 : y' < l.length
      · rw [dif_pos h2]
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have := countP_lt_lt hlt (List.getElem_mem _)
          rw [List.countP_eq_length_filter, List.countP_eq_length_filter, key _ (hidx y' h2),
            key _ (hidx y h1), hval y h1, hval y' h2] at this
          omega
        · have := (hnd.getElem_inj_iff).mp heq
          have h3 := hval y h1
          have h4 := hval y' h2
          simp only [this] at h4
          omega
      · rw [dif_neg h2]
        have := hB _ (List.getElem_mem (hidx y h1))
        omega
    · rw [dif_neg h1, dif_neg (by omega)]
      omega
  · apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    have hi : π[i] < l.length := perm_lt hπ (List.getElem_mem _)
    rw [dif_pos hi]
    congr 1
    rw [hπnd.idxOf_getElem]

/-- counting through an interleaving -/
lemma count_inter {α β : ℕ → ℕ} {a b n : ℕ} (hα : StrictMono α) (hβ : StrictMono β)
    (hcov : ∀ y < n, (∃ x < a, α x = y) ∨ (∃ u < b, β u = y))
    (hdisj : ∀ x < a, ∀ u < b, α x ≠ β u) {t : ℕ} (ht : t ≤ n) :
    t = ((Finset.range a).filter (fun x => α x < t)).card +
      ((Finset.range b).filter (fun u => β u < t)).card := by
  have himg : ((Finset.range a).filter (fun x => α x < t)).image α ∪
      ((Finset.range b).filter (fun u => β u < t)).image β = Finset.range t := by
    ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨x, ⟨_, h⟩, rfl⟩ | ⟨u, ⟨_, h⟩, rfl⟩) <;> exact h
    · intro hy
      rcases hcov y (by omega) with ⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨x, ⟨hx, hy⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, hy⟩, rfl⟩
  have hd : Disjoint (((Finset.range a).filter (fun x => α x < t)).image α)
      (((Finset.range b).filter (fun u => β u < t)).image β) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy hy'
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hy
    obtain ⟨u, ⟨hu, _⟩, h⟩ := hy'
    exact hdisj x hx u hu h.symm
  calc t = (Finset.range t).card := by simp
    _ = _ := by rw [← himg, Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ hα.injective,
          Finset.card_image_of_injective _ hβ.injective]

lemma card_filter_strictMono {α : ℕ → ℕ} (hα : StrictMono α) {a x : ℕ} (hx : x ≤ a) :
    ((Finset.range a).filter (fun y => α y < α x)).card = x := by
  have : (Finset.range a).filter (fun y => α y < α x) = Finset.range x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range, hα.lt_iff_lt]; omega
  rw [this, Finset.card_range]

/-! ### Multisets of slots -/

lemma mcountP_mono {M : Multiset ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ M, p x → q x) : M.countP p ≤ M.countP q := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.countP_cons]
    have := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have ha := h a (Multiset.mem_cons_self _ _)
    split_ifs <;> simp_all <;> omega

lemma countP_le_split (M : Multiset ℕ) (v : ℕ) :
    M.countP (fun x => x ≤ v) = M.countP (fun x => x < v) + M.count v := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.countP_cons, Multiset.count_cons, ih]
    split_ifs <;> omega

lemma multiset_ext_countP {M N : Multiset ℕ}
    (h : ∀ x, M.countP (fun y => y ≤ x) = N.countP (fun y => y ≤ x)) : M = N := by
  have hlt : ∀ (K : Multiset ℕ) v, K.countP (fun x => x < v) =
      if v = 0 then 0 else K.countP (fun x => x ≤ v - 1) := by
    intro K v
    by_cases hv : v = 0
    · rw [if_pos hv, Multiset.countP_eq_zero]; intro x _; omega
    · rw [if_neg hv]; exact Multiset.countP_congr rfl (fun x _ => propext (by omega))
  rw [Multiset.ext]
  intro v
  have h1 := countP_le_split M v
  have h2 := countP_le_split N v
  rw [hlt] at h1 h2
  have := h v
  split_ifs at h1 h2 with hv
  · omega
  · have := h (v - 1); omega

end A022558H3

namespace A022558H3

open A022558C Classical

/-- number of suffix letters of `ρ` (after position `π.length`) above the minimum of the prefix -/
noncomputable def nAbove (π ρ : List ℕ) : ℕ :=
  (ρ.drop π.length).countP (fun y => ∃ x ∈ ρ.take π.length, x < y)

/-- number of suffix letters of `ρ` above the maximum of the prefix (uses of the top slot) -/
noncomputable def nTop (π ρ : List ℕ) : ℕ :=
  (ρ.drop π.length).countP (fun y => ∀ x ∈ ρ.take π.length, x < y)

/-- valid joins with exactly `q` suffix letters above `min P` -/
noncomputable def joinsQ (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ) (q : ℕ) : ℕ :=
  ((Perms (π.length + σ.length)).filter (fun ρ =>
    std (ρ.take π.length) = π ∧ std (ρ.drop π.length) = σ ∧
    Valid ρ (D ∪ {π.length} ∪ E.image (· + π.length)) ∧ nAbove π ρ = q)).card

/-- valid joins with exactly `q` suffix letters above `min P`, `j` of them above `max P` -/
noncomputable def joinsQJ (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ)
    (q j : ℕ) : ℕ :=
  ((Perms (π.length + σ.length)).filter (fun ρ =>
    std (ρ.take π.length) = π ∧ std (ρ.drop π.length) = σ ∧
    Valid ρ (D ∪ {π.length} ∪ E.image (· + π.length)) ∧ nAbove π ρ = q ∧
    nTop π ρ = j)).card

/-- the top slot (above `max P`) is active -/
def TopActive (π : List ℕ) (D : Finset ℕ) : Prop :=
  Valid (π.map (fun x => if π.length ≤ x then x + 1 else x) ++ [π.length]) (insert π.length D)

end A022558H3

namespace A022558H3

open A022558C Classical

/-! ### Counting the joins -/

lemma jn_perms_length' {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.length = n :=
  (mem_Perms.mp h).length_eq.trans List.length_range

lemma card_filter_range_countP (b : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range b).filter p).card = (List.range b).countP (fun x => decide (p x)) := by
  have : (Finset.range b).filter p = ((List.range b).filter (fun x => decide (p x))).toFinset := by
    ext x; simp
  rw [this, List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.countP_eq_length_filter]

lemma countP_map_val (s : Finset ℕ) (f : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.val.map f).countP p = (s.filter (fun u => p (f u))).card := by
  rw [Multiset.countP_map]
  rfl

lemma nAbove_eq {π σ : List ℕ} {α β : ℕ → ℕ} (hπ : π ∈ Perms π.length) (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hα : StrictMono α) :
    nAbove π (π.map α ++ σ.map β) = qOf α β σ.length := by
  unfold nAbove qOf
  rw [List.take_left' (by simp), List.drop_left' (by simp), List.countP_map]
  rw [card_filter_range_countP, ← (mem_Perms.mp hσ).countP_eq]
  apply List.countP_congr
  intro u _
  simp only [Function.comp, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, _, rfl⟩, h⟩
    exact lt_of_le_of_lt (hα.monotone (Nat.zero_le y)) h
  · intro h
    exact ⟨α 0, ⟨0, perm_mem hπ ha, rfl⟩, h⟩

/-- the active slots -/
noncomputable def Kset (π : List ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 π.length).filter (fun v =>
    Valid (π.map (fun x => if v ≤ x then x + 1 else x) ++ [v]) (insert π.length D))

lemma kslot_eq (π : List ℕ) (D : Finset ℕ) : kslot π D = (Kset π D).card := rfl

noncomputable def FM (b : ℕ) (M : Multiset ℕ) (x : ℕ) : ℕ :=
  (b - Multiset.card M) + M.countP (fun y => y ≤ x)

noncomputable def rhoM (π σ : List ℕ) (M : Multiset ℕ) : List ℕ :=
  π.map (alF (FM σ.length M)) ++ σ.map (beF (FM σ.length M) π.length)

section build

variable {π σ : List ℕ} {D E : Finset ℕ}

lemma FM_mono {b : ℕ} {M : Multiset ℕ} : Monotone (FM b M) := by
  intro x y h
  unfold FM
  have := mcountP_mono (M := M) (p := fun z => z ≤ x) (q := fun z => z ≤ y)
    (fun z _ hz => le_trans hz h)
  omega

/-- the join built from a multiset of slots -/
lemma build (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length) (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length)
    (hS : Valid σ E) (M : Multiset ℕ) (hM : ∀ v ∈ M, v ∈ Kset π D)
    (hq : Multiset.card M ≤ expo σ E) :
    rhoM π σ M ∈ Perms (π.length + σ.length) ∧
      std ((rhoM π σ M).take π.length) = π ∧ std ((rhoM π σ M).drop π.length) = σ ∧
      Valid (rhoM π σ M) (D ∪ {π.length} ∪ E.image (· + π.length)) ∧
      nAbove π (rhoM π σ M) = Multiset.card M := by
  set a := π.length
  set b := σ.length
  set q := Multiset.card M
  set F := FM b M
  have hqb : q ≤ b := hq.trans (Nat.findGreatest_le _)
  have hM' : ∀ v ∈ M, 1 ≤ v ∧ v ≤ a := fun v hv => by
    have := hM v hv
    simp only [Kset, Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1
  have hFm : Monotone F := FM_mono
  have hFb : ∀ x, F x ≤ b := fun x => by
    have := Multiset.countP_le_card (fun y => y ≤ x) M
    simp only [F, FM]; omega
  have hF0 : F 0 = b - q := by
    simp only [F, FM]
    rw [Multiset.countP_eq_zero.mpr (fun v hv => by have := hM' v hv; omega)]
    rfl
  have hFa : ∀ x, a ≤ x → F x = b := fun x hx => by
    simp only [F, FM]
    rw [Multiset.countP_eq_card.mpr (fun v hv => by have := hM' v hv; omega)]
    omega
  set α := alF F
  set β := beF F a
  have hα : StrictMono α := alF_strictMono hFm
  have hβ : StrictMono β := beF_strictMono
  have hρ : rhoM π σ M = π.map α ++ σ.map β := rfl
  have htake : (rhoM π σ M).take a = π.map α := by
    rw [hρ]; exact List.take_left' (by simp [a])
  have hdrop : (rhoM π σ M).drop a = σ.map β := by
    rw [hρ]; exact List.drop_left' (by simp [a])
  have hq' : qOf α β b = q := by
    unfold qOf
    have : (Finset.range b).filter (fun u => α 0 < β u) = Finset.Ico (b - q) b := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      rw [alF_lt_beF hFm ha, hF0]
      omega
    rw [this, Nat.card_Ico]; omega
  refine ⟨?_, by rw [htake]; exact std_map hπ hα, by rw [hdrop]; exact std_map hσ hβ, ?_, ?_⟩
  · rw [mem_Perms, perm_range_iff, hρ]
    refine ⟨by simp [a, b], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(jn_perm_nodup hπ).map hα.injective, (jn_perm_nodup hσ).map hβ.injective, ?_⟩
      intro y hy z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      exact alF_ne_beF hFm (perm_lt hπ hx)
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := perm_lt hπ hx
        have := hFb x
        simp only [α, alF]; omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        have := perm_lt hσ hu
        have : ((Finset.range a).filter (fun x => F x ≤ u)).card ≤ a :=
          (Finset.card_filter_le _ _).trans (by simp)
        simp only [β, beF]; omega
  · rw [hρ, valid_join_iff hπ hD hP ha hσ hE hS hα hβ (fun x hx u _ => alF_ne_beF hFm hx), hq']
    refine ⟨(le_expo_iff hσ).mp hq, fun u hu hαu => ?_⟩
    -- the slot of `u` lies in `M`
    have hslot : slotOf α β a u = ((Finset.range a).filter (fun x => F x ≤ u)).card := by
      unfold slotOf
      congr 1
      apply Finset.filter_congr
      intro x hx
      exact alF_lt_beF hFm (Finset.mem_range.mp hx)
    set v := slotOf α β a u
    have hds : ∀ x < a, (F x ≤ u ↔ x < v) := by
      intro x hx
      rw [hslot]
      convert downset_card (P := fun x => F x ≤ u) (a := a)
        (fun x y hxy _ h => le_trans (hFm hxy) h) x hx
    have hu0 : b - q ≤ u := by rw [← hF0]; exact (alF_lt_beF hFm ha).mp hαu
    have hva : v ≤ a := by rw [hslot]; exact (Finset.card_filter_le _ _).trans (by simp)
    have hvM : v ∈ M := by
      by_contra hv
      have hA : u < b - q + M.countP (fun y => y ≤ v) := by
        rcases Nat.lt_or_ge v a with h | h
        · have := (hds v h).not.mpr (lt_irrefl v)
          simp only [F, FM] at this; omega
        · have := hFa v h
          simp only [F, FM] at this; omega
      have hB : M.countP (fun y => y ≤ v) ≤ u - (b - q) := by
        by_cases hv0 : v = 0
        · rw [hv0, Multiset.countP_eq_zero.mpr (fun w hw => by have := hM' w hw; omega)]
          omega
        · have h1 : M.countP (fun y => y ≤ v) = M.countP (fun y => y ≤ v - 1) :=
            Multiset.countP_congr rfl (fun w hw => propext (by
              have : w ≠ v := fun h => hv (h ▸ hw)
              omega))
          have h2 := (hds (v - 1) (by omega)).mpr (by omega)
          simp only [F, FM] at h2
          omega
      omega
    have := hM v hvM
    simp only [Kset, Finset.mem_filter] at this
    exact this.2
  · rw [hρ, nAbove_eq hπ ha hσ hα, hq']

/-- recovering the multiset of slots from a valid join -/
lemma recover (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length) (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length)
    (hS : Valid σ E) (ρ : List ℕ) (hρ : ρ ∈ Perms (π.length + σ.length))
    (h1 : std (ρ.take π.length) = π) (h2 : std (ρ.drop π.length) = σ)
    (hV : Valid ρ (D ∪ {π.length} ∪ E.image (· + π.length))) :
    ∃ M : Multiset ℕ, (∀ v ∈ M, v ∈ Kset π D) ∧ Multiset.card M = nAbove π ρ ∧
      nAbove π ρ ≤ expo σ E ∧ rhoM π σ M = ρ := by
  set a := π.length
  set b := σ.length
  have hρl : ρ.length = a + b := jn_perms_length' hρ
  have hρnd := jn_perm_nodup hρ
  have hρlt : ∀ y ∈ ρ, y < a + b := fun y hy => perm_lt hρ hy
  obtain ⟨α, hα, htake⟩ := std_inv (l := ρ.take a) (π := π) (B := a + b)
    ((List.take_sublist _ _).nodup hρnd) h1 (by simp [hρl]; exact hπ)
    (fun y hy => hρlt y ((List.take_sublist _ _).subset hy))
  obtain ⟨β, hβ, hdrop⟩ := std_inv (l := ρ.drop a) (π := σ) (B := a + b)
    ((List.drop_sublist _ _).nodup hρnd) h2 (by simp [hρl]; exact hσ)
    (fun y hy => hρlt y ((List.drop_sublist _ _).subset hy))
  have hρeq : ρ = π.map α ++ σ.map β := by
    rw [← htake, ← hdrop, List.take_append_drop]
  have hdisj : ∀ x < a, ∀ u < b, α x ≠ β u := by
    intro x hx u hu
    rw [hρeq, List.nodup_append] at hρnd
    exact hρnd.2.2 _ (List.mem_map_of_mem (perm_mem hπ hx)) _
      (List.mem_map_of_mem (perm_mem hσ hu))
  have hcov : ∀ y < a + b, (∃ x < a, α x = y) ∨ (∃ u < b, β u = y) := by
    intro y hy
    have : y ∈ ρ := (mem_Perms.mp hρ).mem_iff.mpr (List.mem_range.mpr hy)
    rw [hρeq, List.mem_append] at this
    rcases this with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨x, perm_lt hπ hx, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨u, perm_lt hσ hu, rfl⟩
  have hαn : ∀ x < a, α x < a + b := fun x hx => hρlt _ (by
    rw [hρeq]; exact List.mem_append_left _ (List.mem_map_of_mem (perm_mem hπ hx)))
  have hβn : ∀ u < b, β u < a + b := fun u hu => hρlt _ (by
    rw [hρeq]; exact List.mem_append_right _ (List.mem_map_of_mem (perm_mem hσ hu)))
  rw [hρeq] at hV
  obtain ⟨hX, hsl⟩ := (valid_join_iff hπ hD hP ha hσ hE hS hα hβ hdisj).mp hV
  have hnA : nAbove π ρ = qOf α β b := by rw [hρeq]; exact nAbove_eq hπ ha hσ hα
  set q := qOf α β b
  set U := (Finset.range b).filter (fun u => α 0 < β u)
  have hUq : U.card = q := by simp only [U, q, qOf]
  have hc : U.card + ((Finset.range b).filter (fun u => ¬ α 0 < β u)).card = b := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range b) (fun u => α 0 < β u)
    simpa using this
  refine ⟨U.val.map (slotOf α β a), ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
    have hu' := Finset.mem_filter.mp (show u ∈ U from hu)
    have hub := Finset.mem_range.mp hu'.1
    simp only [Kset, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hsl u hub hu'.2⟩
    · have := (slotOf_spec hα (u := u) (β := β) 0 ha).mp hu'.2; omega
    · unfold slotOf; exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  · rw [Multiset.card_map, Finset.card_val, hnA, hUq]
  · rw [hnA]; exact (le_expo_iff hσ).mpr hX
  · -- the interleaving is recovered
    set M := U.val.map (slotOf α β a)
    have hMc : Multiset.card M = q := by rw [Multiset.card_map, Finset.card_val, hUq]
    have hF : ∀ x < a, FM b M x = ((Finset.range b).filter (fun u => β u < α x)).card := by
      intro x hx
      unfold FM
      rw [hMc, countP_map_val]
      have hsplit : (Finset.range b).filter (fun u => β u < α x) =
          (Finset.range b).filter (fun u => ¬ α 0 < β u) ∪
            U.filter (fun u => slotOf α β a u ≤ x) := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, U]
        constructor
        · rintro ⟨hu, h⟩
          by_cases h0 : α 0 < β u
          · right
            refine ⟨⟨hu, h0⟩, ?_⟩
            by_contra hh
            have := (slotOf_spec hα (u := u) (β := β) x hx).mpr (by omega)
            omega
          · left; exact ⟨hu, h0⟩
        · rintro (⟨hu, h0⟩ | ⟨⟨hu, h0⟩, hs⟩)
          · refine ⟨hu, ?_⟩
            have := hdisj 0 ha u hu
            have := hα.monotone (Nat.zero_le x)
            omega
          · refine ⟨hu, ?_⟩
            have h3 := (slotOf_spec hα (u := u) (β := β) x hx).not.mpr (by omega)
            have := hdisj x hx u hu
            omega
      have hdj : Disjoint ((Finset.range b).filter (fun u => ¬ α 0 < β u))
          (U.filter (fun u => slotOf α β a u ≤ x)) := by
        rw [Finset.disjoint_left]
        intro u h h'
        simp only [Finset.mem_filter, U] at h h'
        exact h.2 h'.1.2
      rw [hsplit, Finset.card_union_of_disjoint hdj]
      omega
    have hFiff : ∀ x < a, ∀ u < b, (FM b M x ≤ u ↔ α x < β u) := by
      intro x hx u hu
      rw [hF x hx]
      constructor
      · intro h
        by_contra hh
        have hlt : β u < α x := lt_of_le_of_ne (not_lt.mp hh) (fun e => hdisj x hx u hu e.symm)
        have : Finset.range (u + 1) ⊆ (Finset.range b).filter (fun u' => β u' < α x) := by
          intro u' hu'
          simp only [Finset.mem_range] at hu'
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, lt_of_le_of_lt (hβ.monotone (by omega)) hlt⟩
        have := Finset.card_le_card this
        simp at this; omega
      · intro h
        have : (Finset.range b).filter (fun u' => β u' < α x) ⊆ Finset.range u := by
          intro u' hu'
          simp only [Finset.mem_filter, Finset.mem_range] at hu' ⊢
          exact hβ.lt_iff_lt.mp (lt_trans hu'.2 h)
        simpa using Finset.card_le_card this
    unfold rhoM
    rw [hρeq]
    congr 1
    · apply List.map_congr_left
      intro x hx
      have hxa := perm_lt hπ hx
      unfold alF
      rw [hF x hxa]
      have := count_inter hα hβ hcov hdisj (hαn x hxa).le
      rw [card_filter_strictMono hα hxa.le] at this
      omega
    · apply List.map_congr_left
      intro u hu
      have hub := perm_lt hσ hu
      unfold beF
      have hfil : (Finset.range a).filter (fun x => FM b M x ≤ u) =
          (Finset.range a).filter (fun x => α x < β u) := by
        apply Finset.filter_congr
        intro x hx
        exact hFiff x (Finset.mem_range.mp hx) u hub
      rw [hfil]
      have := count_inter hα hβ hcov hdisj (hβn u hub).le
      rw [card_filter_strictMono hβ hub.le] at this
      omega

end build

end A022558H3

namespace A022558H3

open A022558C Classical

theorem joins_card_exact' (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ)
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length) (hS : Valid σ E)
    (_hb : 0 < σ.length) (q : ℕ) :
    joinsQ π D σ E q = if q ≤ expo σ E then (kslot π D + q - 1).choose q else 0 := by
  split_ifs with hq
  · unfold joinsQ
    have hcard : Fintype.card (Sym {v // v ∈ Kset π D} q) = (kslot π D + q - 1).choose q := by
      rw [Sym.card_sym_eq_choose, Fintype.card_coe, kslot_eq]
    rw [← hcard, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun M _ => rhoM π σ (M.1.map Subtype.val)) ?_ ?_ ?_
    · intro M _
      have hMK : ∀ v ∈ M.1.map Subtype.val, v ∈ Kset π D := by
        intro v hv
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hv
        exact w.2
      have hcM : Multiset.card (M.1.map Subtype.val) = q := by
        rw [Multiset.card_map]; exact M.2
      obtain ⟨h1, h2, h3, h4, h5⟩ := build hπ hD hP ha hσ hE hS _ hMK (by rw [hcM]; exact hq)
      rw [Finset.mem_filter]
      exact ⟨h1, h2, h3, h4, by rw [h5, hcM]⟩
    · intro M1 _ M2 _ heq
      set N1 := M1.1.map Subtype.val
      set N2 := M2.1.map Subtype.val
      have hc1 : Multiset.card N1 = q := by rw [Multiset.card_map]; exact M1.2
      have hc2 : Multiset.card N2 = q := by rw [Multiset.card_map]; exact M2.2
      have hle : ∀ (N : Multiset ℕ), (∀ v ∈ N, v ∈ Kset π D) → ∀ v ∈ N, v ≤ π.length := by
        intro N hN v hv
        have := hN v hv
        simp only [Kset, Finset.mem_filter, Finset.mem_Icc] at this
        exact this.1.2
      have hK1 : ∀ v ∈ N1, v ∈ Kset π D := by
        intro v hv; obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hv; exact w.2
      have hK2 : ∀ v ∈ N2, v ∈ Kset π D := by
        intro v hv; obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hv; exact w.2
      unfold rhoM at heq
      have hmap := (List.append_inj heq (by simp)).1
      rw [List.map_inj_left] at hmap
      have hN : N1 = N2 := by
        apply multiset_ext_countP
        intro x
        rcases Nat.lt_or_ge x π.length with hx | hx
        · have := hmap x (perm_mem hπ hx)
          unfold alF FM at this
          omega
        · rw [Multiset.countP_eq_card.mpr (fun v hv => le_trans (hle N1 hK1 v hv) hx),
            Multiset.countP_eq_card.mpr (fun v hv => le_trans (hle N2 hK2 v hv) hx), hc1, hc2]
      have := Multiset.map_injective Subtype.val_injective hN
      exact Subtype.ext this
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hρP, h1, h2, h3, h4⟩ := hρ
      obtain ⟨N, hNK, hNc, _, hN⟩ := recover hπ hD hP ha hσ hE hS ρ hρP h1 h2 h3
      refine ⟨⟨N.attach.map (fun v => (⟨v.1, hNK v.1 v.2⟩ : {v // v ∈ Kset π D})),
        by rw [Multiset.card_map, Multiset.card_attach, hNc, h4]⟩, Finset.mem_univ _, ?_⟩
      have : (N.attach.map (fun v => (⟨v.1, hNK v.1 v.2⟩ : {v // v ∈ Kset π D}))).map
          Subtype.val = N := by
        rw [Multiset.map_map]; exact Multiset.attach_map_val N
      show rhoM π σ ((N.attach.map _).map Subtype.val) = ρ
      rw [this, hN]
  · unfold joinsQ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ρ hρP ⟨h1, h2, h3, h4⟩
    obtain ⟨_, _, _, hle, _⟩ := recover hπ hD hP ha hσ hE hS ρ hρP h1 h2 h3
    omega

theorem joins_card' (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ)
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length) (hS : Valid σ E)
    (hb : 0 < σ.length) :
    joins π D σ E = ∑ q ∈ Finset.range (expo σ E + 1), (kslot π D + q - 1).choose q := by
  unfold joins
  rw [Finset.card_eq_sum_card_fiberwise (f := nAbove π) (t := Finset.range (expo σ E + 1))]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    have := joins_card_exact' π D σ E hπ hD hP ha hσ hE hS hb q
    rw [if_pos (by omega)] at this
    rw [← this]
    unfold joinsQ
    congr 1
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    simp only [and_assoc]
  · intro ρ hρ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hρ
    obtain ⟨hρP, h1, h2, h3⟩ := hρ
    obtain ⟨_, _, _, hle, _⟩ := recover hπ hD hP ha hσ hE hS ρ hρP h1 h2 h3
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

end A022558H3


-- ===== H3_coreM_top =====

/-!
Proof of `joins_card_top` (PDF Section 2 transition): among the valid joins with `q` suffix
letters above `min P`, those with exactly `j` letters above `max P` correspond to the multisets
of `q` active slots containing the top slot `π.length` exactly `j` times.
-/

namespace A022558H3

open A022558C Classical

lemma cmt_count_range (n t : ℕ) : (List.range n).countP (fun y => decide (t ≤ y)) = n - t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : t ≤ n
    · simp [h]; omega
    · simp [h]; omega

/-- the value of `FM` just below the top slot -/
lemma cmt_FM_top {a b : ℕ} {M : Multiset ℕ} (ha : 0 < a) (hM : ∀ v ∈ M, v ≤ a)
    (hq : Multiset.card M ≤ b) : FM b M (a - 1) = b - M.count a := by
  unfold FM
  have h1 : M.countP (fun y => y ≤ a - 1) = M.countP (fun y => y < a) :=
    Multiset.countP_congr rfl (fun y _ => propext (by omega))
  have h2 := countP_le_split M a
  have h3 : M.countP (fun y => y ≤ a) = Multiset.card M := Multiset.countP_eq_card.mpr hM
  have h4 : M.count a ≤ Multiset.card M := Multiset.count_le_card a M
  rw [h1]
  omega

/-- in the join built from `M`, the suffix letters above `max P` are the uses of the top slot -/
lemma cmt_nTop_rhoM {π σ : List ℕ} {M : Multiset ℕ} (hπ : π ∈ Perms π.length)
    (ha : 0 < π.length) (hσ : σ ∈ Perms σ.length) (hM : ∀ v ∈ M, v ≤ π.length)
    (hq : Multiset.card M ≤ σ.length) :
    nTop π (rhoM π σ M) = M.count π.length := by
  have hFm : Monotone (FM σ.length M) := FM_mono
  have hFt : FM σ.length M (π.length - 1) = σ.length - M.count π.length :=
    cmt_FM_top ha hM hq
  have hc : M.count π.length ≤ σ.length := (Multiset.count_le_card _ M).trans hq
  unfold nTop rhoM
  rw [List.take_left' (by simp), List.drop_left' (by simp), List.countP_map]
  refine Eq.trans (List.countP_congr
    (q := fun u => decide (σ.length - M.count π.length ≤ u)) ?_) ?_
  · intro u _
    simp only [Function.comp, decide_eq_true_eq, List.mem_map]
    constructor
    · intro h
      have h1 := h (alF (FM σ.length M) (π.length - 1))
        ⟨π.length - 1, perm_mem hπ (by omega), rfl⟩
      rw [alF_lt_beF hFm (by omega), hFt] at h1
      exact h1
    · rintro h _ ⟨x, hx, rfl⟩
      have hxa := perm_lt hπ hx
      rw [alF_lt_beF hFm hxa]
      have := hFm (show x ≤ π.length - 1 by omega)
      omega
  · rw [(mem_Perms.mp hσ).countP_eq, cmt_count_range]
    omega

/-- the multiset of slots is determined by the join -/
lemma cmt_rhoM_inj {π σ : List ℕ} {M1 M2 : Multiset ℕ} (hπ : π ∈ Perms π.length)
    (h1 : ∀ v ∈ M1, v ≤ π.length) (h2 : ∀ v ∈ M2, v ≤ π.length)
    (hc : Multiset.card M1 = Multiset.card M2)
    (heq : rhoM π σ M1 = rhoM π σ M2) : M1 = M2 := by
  unfold rhoM at heq
  have hmap := (List.append_inj heq (by simp)).1
  rw [List.map_inj_left] at hmap
  apply multiset_ext_countP
  intro x
  rcases Nat.lt_or_ge x π.length with hx | hx
  · have := hmap x (perm_mem hπ hx)
    unfold alF FM at this
    omega
  · rw [Multiset.countP_eq_card.mpr (fun v hv => le_trans (h1 v hv) hx),
      Multiset.countP_eq_card.mpr (fun v hv => le_trans (h2 v hv) hx), hc]

/-- (PDF Section 2 transition) split by uses `j` of the active top slot -/
theorem joins_card_top' (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ)
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length) (hS : Valid σ E)
    (_hb : 0 < σ.length) (htop : TopActive π D) (q j : ℕ) (hj : j ≤ q) :
    joinsQJ π D σ E q j =
      if q ≤ expo σ E then Nat.multichoose (kslot π D - 1) (q - j) else 0 := by
  have hKle : ∀ v ∈ Kset π D, v ≤ π.length := by
    intro v hv
    simp only [Kset, Finset.mem_filter, Finset.mem_Icc] at hv
    exact hv.1.2
  have haK : π.length ∈ Kset π D := by
    simp only [Kset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ha, le_rfl⟩, htop⟩
  split_ifs with hq
  · have hqb : q ≤ σ.length := hq.trans (Nat.findGreatest_le _)
    unfold joinsQJ
    have hcard : Fintype.card (Sym {v // v ∈ (Kset π D).erase π.length} (q - j)) =
        Nat.multichoose (kslot π D - 1) (q - j) := by
      rw [Sym.card_sym_eq_multichoose, Fintype.card_coe, Finset.card_erase_of_mem haK,
        kslot_eq]
    rw [← hcard, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun M _ => rhoM π σ (M.1.map Subtype.val + Multiset.replicate j π.length)) ?_ ?_ ?_
    · intro M _
      have hNK : ∀ v ∈ M.1.map Subtype.val + Multiset.replicate j π.length,
          v ∈ Kset π D := by
        intro v hv
        rcases Multiset.mem_add.mp hv with h | h
        · obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp h
          exact Finset.mem_of_mem_erase w.2
        · rw [Multiset.eq_of_mem_replicate h]
          exact haK
      have hNc : Multiset.card (M.1.map Subtype.val + Multiset.replicate j π.length) = q := by
        rw [Multiset.card_add, Multiset.card_map, M.2, Multiset.card_replicate]
        omega
      have hcnt : (M.1.map Subtype.val + Multiset.replicate j π.length).count π.length = j := by
        rw [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero_of_notMem, zero_add]
        intro h
        obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp h
        exact (Finset.mem_erase.mp w.2).1 hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := build hπ hD hP ha hσ hE hS _ hNK (by rw [hNc]; exact hq)
      rw [Finset.mem_filter]
      refine ⟨h1, h2, h3, h4, by rw [h5, hNc], ?_⟩
      rw [cmt_nTop_rhoM hπ ha hσ (fun v hv => hKle v (hNK v hv)) (by rw [hNc]; exact hqb),
        hcnt]
    · intro M1 _ M2 _ heq
      have hK : ∀ M : Sym {v // v ∈ (Kset π D).erase π.length} (q - j),
          ∀ v ∈ M.1.map Subtype.val + Multiset.replicate j π.length, v ≤ π.length := by
        intro M v hv
        rcases Multiset.mem_add.mp hv with h | h
        · obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp h
          exact hKle _ (Finset.mem_of_mem_erase w.2)
        · rw [Multiset.eq_of_mem_replicate h]
      have hinj := cmt_rhoM_inj hπ (hK M1) (hK M2)
        (by rw [Multiset.card_add, Multiset.card_add, Multiset.card_map, Multiset.card_map,
          M1.2, M2.2]) heq
      exact Subtype.ext (Multiset.map_injective Subtype.val_injective (add_right_cancel hinj))
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hρP, h1, h2, h3, h4, h5⟩ := hρ
      obtain ⟨M, hMK, hMc, _, hM⟩ := recover hπ hD hP ha hσ hE hS ρ hρP h1 h2 h3
      have hcnt : M.count π.length = j := by
        rw [← cmt_nTop_rhoM hπ ha hσ (fun v hv => hKle v (hMK v hv))
          (by rw [hMc, h4]; exact hqb), hM, h5]
      have hsplit : M.filter (fun v => ¬ v = π.length) + Multiset.replicate j π.length = M := by
        have h := Multiset.filter_add_not (p := fun v => v = π.length) M
        rw [Multiset.filter_eq', hcnt, add_comm] at h
        exact h
      have hNK' : ∀ v ∈ M.filter (fun v => ¬ v = π.length),
          v ∈ (Kset π D).erase π.length := by
        intro v hv
        rw [Multiset.mem_filter] at hv
        exact Finset.mem_erase.mpr ⟨hv.2, hMK v hv.1⟩
      have hNc : Multiset.card (M.filter (fun v => ¬ v = π.length)) = q - j := by
        have := congrArg Multiset.card hsplit
        rw [Multiset.card_add, Multiset.card_replicate, hMc, h4] at this
        omega
      refine ⟨⟨(M.filter (fun v => ¬ v = π.length)).attach.map
          (fun v => (⟨v.1, hNK' v.1 v.2⟩ : {v // v ∈ (Kset π D).erase π.length})),
        by rw [Multiset.card_map, Multiset.card_attach, hNc]⟩, Finset.mem_univ _, ?_⟩
      have hval : ((M.filter (fun v => ¬ v = π.length)).attach.map
          (fun v => (⟨v.1, hNK' v.1 v.2⟩ : {v // v ∈ (Kset π D).erase π.length}))).map
          Subtype.val = M.filter (fun v => ¬ v = π.length) := by
        rw [Multiset.map_map]
        exact Multiset.attach_map_val _
      show rhoM π σ (((M.filter (fun v => ¬ v = π.length)).attach.map _).map Subtype.val +
        Multiset.replicate j π.length) = ρ
      rw [hval, hsplit, hM]
  · unfold joinsQJ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ρ hρP ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨_, _, _, hle, _⟩ := recover hπ hD hP ha hσ hE hS ρ hρP h1 h2 h3
    omega

end A022558H3


-- ===== H3J_exact =====

/-! Refined forms of Lemma 1 (gluing): counts by the number `q` of suffix letters above
`min P`, and by the number `j` of those above `max P` (the top slot). -/

namespace A022558H3

open A022558C Classical

-- definitions `nAbove`, `nTop`, `joinsQ`, `joinsQJ`, `TopActive` live in `Work/H3_joins.lean`

/-- (PDF Lemma 1, exact form) -/
theorem joins_card_exact (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ)
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length) (hS : Valid σ E)
    (hb : 0 < σ.length) (q : ℕ) :
    joinsQ π D σ E q = if q ≤ expo σ E then (kslot π D + q - 1).choose q else 0 :=
  joins_card_exact' π D σ E hπ hD hP ha hσ hE hS hb q

/-- (PDF Section 2 transition) split by uses `j` of the active top slot -/
theorem joins_card_top (π : List ℕ) (D : Finset ℕ) (σ : List ℕ) (E : Finset ℕ)
    (hπ : π ∈ Perms π.length) (hD : D ⊆ Finset.Ioo 0 π.length) (hP : Valid π D)
    (ha : 0 < π.length)
    (hσ : σ ∈ Perms σ.length) (hE : E ⊆ Finset.Ioo 0 σ.length) (hS : Valid σ E)
    (hb : 0 < σ.length) (htop : TopActive π D) (q j : ℕ) (hj : j ≤ q) :
    joinsQJ π D σ E q j =
      if q ≤ expo σ E then Nat.multichoose (kslot π D - 1) (q - j) else 0 :=
  joins_card_top' π D σ E hπ hD hP ha hσ hE hS hb htop q j hj

end A022558H3


-- ===== H3_coreF_std =====

/-! Standardization through ranks (self-contained copies for the `cf` files). -/

namespace A022558H3

open A022558C Classical

/-- rank of `x` in `l` -/
def cfRk (l : List ℕ) (x : ℕ) : ℕ := (l.filter (· < x)).length

lemma cf_std_eq' (l : List ℕ) : std l = l.map (cfRk l) := rfl

lemma cf_countP_lt {p q : ℕ → Bool} {l : List ℕ} (hpq : ∀ z, p z = true → q z = true) {x : ℕ}
    (hx : x ∈ l) (hq : q x = true) (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hp, hq]; simp
      exact List.countP_mono_left (fun z _ hz => hpq z hz)
    · have := ih hx
      by_cases hy : p y = true
      · rw [if_pos hy, if_pos (hpq y hy)]; omega
      · rw [if_neg hy]; split_ifs <;> omega

lemma cf_rk_strictMonoOn (l : List ℕ) : StrictMonoOn (cfRk l) {x | x ∈ l} := by
  intro x hx y hy hxy
  unfold cfRk
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact cf_countP_lt (fun z hz => by simp at hz ⊢; omega) hx (by simp [hxy]) (by simp)

lemma cf_rk_lt (l : List ℕ) {x : ℕ} (hx : x ∈ l) : cfRk l x < l.length := by
  unfold cfRk
  rw [← List.countP_eq_length_filter, ← List.countP_true]
  exact cf_countP_lt (fun z _ => rfl) hx rfl (by simp)

lemma cf_std_perm {l : List ℕ} (hl : l.Nodup) : std l ∈ Perms l.length := by
  rw [mem_Perms, perm_range_iff, cf_std_eq']
  refine ⟨by simp, hl.map_on (fun x hx y hy h => (cf_rk_strictMonoOn l).injOn hx hy h), ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact cf_rk_lt l hy

lemma cf_inC_std (l : List ℕ) : InC (std l) ↔ InC l := by
  rw [cf_std_eq']
  exact inC_map' (fun x hx y hy => (cf_rk_strictMonoOn l).lt_iff_lt hx hy)

end A022558H3


-- ===== H3_coreF_defs =====

/-!
PDF route to `core_star` (Lemma 2): the two-index family `cfX r j n`.

`cfX r j n` counts members of `C` of length `n` whose bottom `r` letters are exposed in the
reverse-complement sense (`BotExp`), whose top `j` letters are exposed, and in which every
bottom-`r` letter stands to the left of every top-`j` letter (`BT`).
-/

namespace A022558H3

open A022558C Classical

/-- reverse-complement dual of exposure: the bottom `r` letters increase and, before the last
of them, every earlier stretch of other letters lies above every later stretch -/
def BotExp (r : ℕ) (σ : List ℕ) : Prop :=
  r ≤ σ.length ∧
  (∀ i j (hi : i < σ.length) (hj : j < σ.length), i < j → σ[i] < r → σ[j] < r → σ[i] < σ[j]) ∧
  ¬ ∃ c j e i, ∃ (hc : c < σ.length) (hj : j < σ.length) (he : e < σ.length)
      (hi : i < σ.length), c < j ∧ j < e ∧ e < i ∧ σ[j] < r ∧ σ[i] < r ∧ r ≤ σ[c] ∧
      r ≤ σ[e] ∧ σ[c] < σ[e]

/-- every bottom-`r` letter is to the left of every top-`j` letter -/
def BT (r j : ℕ) (σ : List ℕ) : Prop :=
  ∀ i k (hi : i < σ.length) (hk : k < σ.length), σ[i] < r → σ.length ≤ σ[k] + j → i < k

/-- rank `r`, state at least `j`, length `n` -/
noncomputable def cfX (r j n : ℕ) : ℕ :=
  ((Perms n).filter (fun l => InC l ∧ BotExp r l ∧ Exposed j l ∅ ∧ BT r j l)).card

lemma cf_len {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.length = n :=
  ((perm_range_iff l).mp (mem_Perms.mp h)).1

lemma cf_nodup {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.Nodup :=
  ((perm_range_iff l).mp (mem_Perms.mp h)).2.1

lemma cf_lt {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) (i : ℕ) (hi : i < l.length) : l[i] < n :=
  ((perm_range_iff l).mp (mem_Perms.mp h)).2.2 _ (List.getElem_mem hi)

lemma cf_inj {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : l[i] = l[j]) : i = j :=
  ((cf_nodup h).getElem_inj_iff).mp hij

lemma cfX_zero (r j n : ℕ) (h : n < j) : cfX r j n = 0 := by
  unfold cfX
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l hl ⟨-, -, he, -⟩
  have := he.1
  rw [cf_len hl] at this
  omega

lemma cf_botExp_zero (l : List ℕ) : BotExp 0 l := by
  refine ⟨Nat.zero_le _, fun i j hi hj _ h => absurd h (by omega), ?_⟩
  rintro ⟨c, j, e, i, hc, hj, he, hi, -, -, -, h, -⟩
  omega

lemma cf_BT_zero (j : ℕ) (l : List ℕ) : BT 0 j l := fun i k hi hk h => absurd h (by omega)

lemma cf_exposed_one {n : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (hn : 0 < n) : Exposed 1 l ∅ := by
  have hlen := cf_len hl
  have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l.length ≤ l[i] + 1 →
      l.length ≤ l[j] + 1 → False := by
    intro i j hi hj hij h1 h2
    have a := cf_lt hl i hi
    have b := cf_lt hl j hj
    have := cf_inj hl hi hj (by omega)
    omega
  refine ⟨by omega, fun i j hi hj hij h1 h2 => (key i j hi hj hij h1 h2).elim, ?_⟩
  rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, h1, h2, -⟩
  exact key i j hi hj (by omega) h1 h2

lemma cfX_F1 (q N : ℕ) (hq : 1 ≤ q) : Sf 0 q N = cfX 0 q N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [cfX_zero 0 q 0 (by omega)]
    unfold Sf
    simp
  · rw [ec_Sf0 q N hN]
    unfold cfX
    congr 1
    apply Finset.filter_congr
    intro l _
    simp only [cf_botExp_zero, cf_BT_zero, true_and, and_true]

lemma cfX_F5 (n : ℕ) : cfX 0 0 n = cfX 0 1 n + if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cfX_zero 0 1 0 (by omega)]
    simp only [if_true, zero_add]
    unfold cfX
    rw [Finset.card_eq_one]
    refine ⟨[], ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_Perms, List.range_zero,
      List.perm_nil]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, ec_range_inC 0, cf_botExp_zero _, ec_exposed_zero (ec_range_perm 0) ∅,
        cf_BT_zero _ _⟩
  · rw [if_neg (by omega), add_zero]
    unfold cfX
    congr 1
    apply Finset.filter_congr
    intro l hl
    simp only [cf_botExp_zero, cf_BT_zero, true_and, and_true]
    exact ⟨fun h => ⟨h.1, cf_exposed_one hl hn⟩, fun h => ⟨h.1, ec_exposed_zero hl ∅⟩⟩

end A022558H3


-- ===== H3_coreF_K =====

/-! Structural lemmas for the growth step `P · min · S` (PDF Lemma 2, transition). -/

namespace A022558H3

open A022558C Classical

/-! ### Ranks -/

lemma cf_rk_eq (D : List ℕ) (y : ℕ) : cfRk D y = D.countP (fun z => decide (z < y)) := by
  unfold cfRk
  rw [List.countP_eq_length_filter]

/-- for an up-closed predicate, the top letters are exactly those satisfying it -/
lemma cf_rk_up {D : List ℕ} (p : ℕ → Bool) (hp : ∀ x y, x < y → p x = true → p y = true)
    {y : ℕ} (hy : y ∈ D) : D.length ≤ cfRk D y + D.countP p ↔ p y = true := by
  have hsum := List.length_eq_countP_add_countP p (l := D)
  rw [cf_rk_eq]
  constructor
  · intro h
    by_contra hn
    have hn' : p y = false := by simpa using hn
    have := cf_countP_lt (p := fun z => decide (z < y)) (q := fun z => !p z) (l := D)
      (fun z hz => by
        have hz' : z < y := by simpa using hz
        cases hpz : p z
        · rfl
        · rw [hp z y hz' hpz] at hn'; cases hn') hy (by simp [hn']) (by simp)
    have e : D.countP (fun a => ¬ p a = true) = D.countP (fun z => !p z) := by
      apply List.countP_congr
      intro z _
      simp
    omega
  · intro h
    have : D.countP (fun z => !p z) ≤ D.countP (fun z => decide (z < y)) := by
      apply List.countP_mono_left
      intro z _ hz
      have hz' : p z = false := by simpa using hz
      have : z < y := by
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt
        · rw [h] at hz'; cases hz'
        · rw [hp y z hlt h] at hz'; cases hz'
      simpa using this
    have e : D.countP (fun a => ¬ p a = true) = D.countP (fun z => !p z) := by
      apply List.countP_congr
      intro z _
      simp
    omega

lemma cf_rk_le {D : List ℕ} (hD : D.Nodup) (y : ℕ) : cfRk D y ≤ y := by
  unfold cfRk
  have hsub : D.filter (· < y) ⊆ List.range y := by
    intro z hz
    have := (List.mem_filter.mp hz).2
    exact List.mem_range.mpr (by simpa using this)
  have := (List.subperm_of_subset (hD.filter _) hsub).length_le
  simpa using this

lemma cf_rk_small {D : List ℕ} {r : ℕ} (h : ∀ v < r, v ∈ D) (hD : D.Nodup) {y : ℕ} :
    cfRk D y < r ↔ y < r := by
  constructor
  · intro hlt
    by_contra hge
    have hsub : List.range r ⊆ D.filter (· < y) := by
      intro z hz
      have hz' := List.mem_range.mp hz
      exact List.mem_filter.mpr ⟨h z hz', by simp; omega⟩
    have := (List.subperm_of_subset List.nodup_range hsub).length_le
    unfold cfRk at hlt
    simp at this
    omega
  · intro hlt
    have := cf_rk_le hD y
    omega

lemma cf_count_range (n t : ℕ) : (List.range n).countP (fun y => decide (t ≤ y)) = n - t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : t ≤ n
    · simp [h]; omega
    · simp [h]; omega

lemma cf_count_ge {n : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (t : ℕ) :
    ρ.countP (fun y => decide (t ≤ y)) = n - t := by
  rw [(mem_Perms.mp hρ).countP_eq, cf_count_range]

lemma cf_mem_take {ρ : List ℕ} {a x : ℕ} (ha : a ≤ ρ.length) :
    x ∈ ρ.take a ↔ ∃ c, ∃ hc : c < a, ρ[c]'(by omega) = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc' : c < a := by simp at hc; omega
    exact ⟨c, hc', by simp⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, by simp; omega, by simp⟩

end A022558H3


-- ===== H3_coreF_K2 =====

/-! The structural skeleton of the growth step, on abstract lists. -/

namespace A022558H3

open A022558C Classical

set_option maxHeartbeats 1600000 in
/-- skeleton: `π = T · 0 · D` (shifted), `S` the standardization of `D`, `q` letters of `D`
above `min T`, `t` letters of `D` above `max T` -/
lemma cfK_skel {π S D : List ℕ} {T : ℕ → ℕ} {a n b r q t j : ℕ}
    (hLπ : π.length = n + 1) (hLD : D.length = b) (hLS : S.length = b) (hn : a + b = n)
    (ha : 1 ≤ a)
    (hlo : ∀ c (hc : c < a), π[c]'(by omega) = T c + 1)
    (hmid : π[a]'(by omega) = 0)
    (hhi : ∀ i (hi : i < b), π[a + 1 + i]'(by omega) = D[i]'(by omega) + 1)
    (ho : ∀ i k (hi : i < b) (hk : k < b),
      S[i]'(by omega) < S[k]'(by omega) ↔ D[i]'(by omega) < D[k]'(by omega))
    (h2 : ∀ i (hi : i < b), b ≤ S[i]'(by omega) + q ↔ ∃ c, c < a ∧ T c < D[i]'(by omega))
    (h3 : ∀ i (hi : i < b), b ≤ S[i]'(by omega) + t ↔ ∀ c, c < a → T c < D[i]'(by omega))
    (htq : t ≤ q) (hqb : q ≤ b)
    (h1 : (∀ c, c < a → r ≤ T c) → r ≤ n →
      r ≤ b ∧ ∀ i (hi : i < b), (S[i]'(by omega) < r ↔ D[i]'(by omega) < r))
    (h5 : j ≤ t → (∀ c, c < a → T c + j < n) ∧
      ∀ i (hi : i < b), (b ≤ S[i]'(by omega) + j ↔ n ≤ D[i]'(by omega) + j))
    (h6 : j ≤ n → (∀ c, c < a → T c + j < n) → j ≤ t)
    (hE : Exposed q S ∅)
    (hbot : BotExp r S → BT r q S → ∀ c, c < a → r ≤ T c) :
    (BotExp (r + 1) π ∧ Exposed j π ∅ ∧ BT (r + 1) j π) ↔ (BotExp r S ∧ BT r q S ∧ j ≤ t) := by
  have hpos : ∀ x (hx : x < π.length), (∃ _ : x < a, π[x] = T x + 1) ∨ (x = a ∧ π[x] = 0) ∨
      (∃ i, ∃ hi : i < b, x = a + 1 + i ∧ π[x] = D[i]'(by omega) + 1) := by
    intro x hx
    by_cases hxa : x < a
    · exact Or.inl ⟨hxa, hlo x hxa⟩
    by_cases hxe : x = a
    · subst hxe
      exact Or.inr (Or.inl ⟨rfl, hmid⟩)
    · refine Or.inr (Or.inr ⟨x - a - 1, by omega, by omega, ?_⟩)
      have := hhi (x - a - 1) (by omega)
      simp only [show a + 1 + (x - a - 1) = x by omega] at this
      exact this
  constructor
  · rintro ⟨⟨B0, B1, B2⟩, E1, T1⟩
    have hT : ∀ c, c < a → r ≤ T c := by
      intro c hc
      by_contra hlt
      have := B1 c a (by omega) (by omega) hc (by rw [hlo c hc]; omega) (by rw [hmid]; omega)
      rw [hmid] at this
      omega
    obtain ⟨hrb, h1'⟩ := h1 hT (by omega)
    have hjn : j ≤ n := by
      by_contra h
      have := T1 a a (by omega) (by omega) (by rw [hmid]; omega) (by rw [hmid]; omega)
      omega
    have hTj : ∀ c, c < a → T c + j < n := by
      intro c hc
      by_contra h
      have := T1 a c (by omega) (by omega) (by rw [hmid]; omega) (by rw [hlo c hc]; omega)
      omega
    refine ⟨⟨by omega, ?_, ?_⟩, ?_, h6 hjn hTj⟩
    · intro i k hi hk hik ti tk
      have di := (h1' i (by omega)).mp ti
      have dk := (h1' k (by omega)).mp tk
      have e := B1 (a + 1 + i) (a + 1 + k) (by omega) (by omega) (by omega)
        (by rw [hhi i (by omega)]; omega) (by rw [hhi k (by omega)]; omega)
      rw [hhi i (by omega), hhi k (by omega)] at e
      exact (ho i k (by omega) (by omega)).mpr (by omega)
    · rintro ⟨c, j0, e, i, hc, hj0, he, hi, hcj, hje, hei, tj, ti, tc, te, hce⟩
      have dj := (h1' j0 (by omega)).mp tj
      have di := (h1' i (by omega)).mp ti
      have dc : r ≤ D[c]'(by omega) := by
        by_contra h
        have := (h1' c (by omega)).mpr (by omega)
        omega
      have de : r ≤ D[e]'(by omega) := by
        by_contra h
        have := (h1' e (by omega)).mpr (by omega)
        omega
      have dce := (ho c e (by omega) (by omega)).mp hce
      exact B2 ⟨a + 1 + c, a + 1 + j0, a + 1 + e, a + 1 + i, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega,
        by rw [hhi j0 (by omega)]; omega, by rw [hhi i (by omega)]; omega,
        by rw [hhi c (by omega)]; omega, by rw [hhi e (by omega)]; omega,
        by rw [hhi c (by omega), hhi e (by omega)]; omega⟩
    · intro i k hi hk ti tk
      obtain ⟨c, hc, hck⟩ := (h2 k (by omega)).mp (by omega)
      have di := (h1' i (by omega)).mp ti
      have hTc := hT c hc
      by_contra hki
      have hne : k ≠ i := by
        rintro rfl
        omega
      exact B2 ⟨c, a, a + 1 + k, a + 1 + i, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by rw [hmid]; omega, by rw [hhi i (by omega)]; omega,
        by rw [hlo c hc]; omega, by rw [hhi k (by omega)]; omega,
        by rw [hlo c hc, hhi k (by omega)]; omega⟩
  · rintro ⟨⟨C0, C1, C2⟩, T2, hjt⟩
    have hT := hbot ⟨C0, C1, C2⟩ T2
    obtain ⟨hrb, h1'⟩ := h1 hT (by omega)
    obtain ⟨hTj, h5'⟩ := h5 hjt
    obtain ⟨F0, F1, F2⟩ := ec_exposed_mono hE (by omega : j ≤ q)
    have htop : ∀ x (hx : x < π.length), π.length ≤ π[x] + j →
        ∃ i, ∃ hi : i < b, x = a + 1 + i ∧ π[x] = D[i]'(by omega) + 1 ∧
          b ≤ S[i]'(by omega) + j := by
      intro x hx tx
      rcases hpos x hx with ⟨h, ex⟩ | ⟨h, ex⟩ | ⟨i, hi, hxi, ex⟩
      · rw [ex] at tx
        have := hTj x h
        omega
      · rw [ex] at tx
        omega
      · rw [ex] at tx
        exact ⟨i, hi, hxi, ex, (h5' i hi).mpr (by omega)⟩
    refine ⟨⟨by omega, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩, ?_⟩
    · intro x y hx hy hxy tx ty
      rcases hpos x hx with ⟨h, ex⟩ | ⟨h, ex⟩ | ⟨i, hi, hxi, ex⟩
      · rw [ex] at tx
        have := hT x h
        omega
      · rcases hpos y hy with ⟨h', ey⟩ | ⟨h', ey⟩ | ⟨k, hk, hyk, ey⟩
        · omega
        · omega
        · rw [ex, ey]
          omega
      · rcases hpos y hy with ⟨h', ey⟩ | ⟨h', ey⟩ | ⟨k, hk, hyk, ey⟩
        · omega
        · omega
        · rw [ex] at tx ⊢
          rw [ey] at ty ⊢
          have := C1 i k (by omega) (by omega) (by omega) ((h1' i hi).mpr (by omega))
            ((h1' k hk).mpr (by omega))
          have := (ho i k hi hk).mp this
          omega
    · rintro ⟨c, j0, e, i, hc, hj0, he, hi, hcj, hje, hei, tj, ti, tc, te, hce⟩
      have hj0a : a ≤ j0 := by
        rcases hpos j0 hj0 with ⟨h, ex⟩ | ⟨h, ex⟩ | ⟨_, _, h, _⟩
        · rw [ex] at tj
          have := hT j0 h
          omega
        · omega
        · omega
      rcases hpos e he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨e', he', hee, ee⟩
      · omega
      · omega
      rcases hpos i hi with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i', hi', hii, ei⟩
      · omega
      · omega
      rw [ee] at te hce
      rw [ei] at ti
      rcases hpos c hc with ⟨h, ec⟩ | ⟨h, ec⟩ | ⟨c', hc', hcc, ec⟩
      · rw [ec] at hce
        have s2 := (h2 e' he').mpr ⟨c, h, by omega⟩
        have := T2 i' e' (by omega) (by omega) ((h1' i' hi').mpr (by omega)) (by omega)
        omega
      · rw [ec] at tc
        omega
      · rw [ec] at tc hce
        rcases hpos j0 hj0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j', hj', hjj, ej⟩
        · omega
        · omega
        rw [ej] at tj
        have sc : r ≤ S[c']'(by omega) := by
          by_contra h
          have := (h1' c' hc').mp (by omega)
          omega
        have se : r ≤ S[e']'(by omega) := by
          by_contra h
          have := (h1' e' he').mp (by omega)
          omega
        exact C2 ⟨c', j', e', i', by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, (h1' j' hj').mpr (by omega), (h1' i' hi').mpr (by omega), sc, se,
          (ho c' e' hc' he').mpr (by omega)⟩
    · intro x y hx hy hxy tx ty
      obtain ⟨i, hi, hxi, ex, sx⟩ := htop x hx tx
      obtain ⟨k, hk, hyk, ey, sy⟩ := htop y hy ty
      rw [ex, ey]
      have := (F1 i k (by omega) (by omega) (by omega) (by omega) (by omega)).1
      have := (ho i k hi hk).mp this
      exact ⟨by omega, fun g hg => by simp at hg⟩
    · rintro ⟨x, e, y, c, hx, he, hy, hc, hxe, hey, hyc, tx, ty, te, tc, hec⟩
      obtain ⟨i, hi, hxi, ex, sx⟩ := htop x hx tx
      obtain ⟨k, hk, hyk, ey, sy⟩ := htop y hy ty
      rcases hpos e he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨e', he', hee, ee⟩
      · omega
      · omega
      rcases hpos c hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨c', hc', hcc, ec⟩
      · omega
      · omega
      rw [ee] at te hec
      rw [ec] at tc hec
      have se : S[e']'(by omega) + j < S.length := by
        by_contra h
        have := (h5' e' he').mp (by omega)
        omega
      have sc : S[c']'(by omega) + j < S.length := by
        by_contra h
        have := (h5' c' hc').mp (by omega)
        omega
      exact F2 ⟨i, e', k, c', by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, se, sc, (ho e' c' he' hc').mpr (by omega)⟩
    · intro x y hx hy tx ty
      obtain ⟨k, hk, hyk, ey, sy⟩ := htop y hy ty
      rcases hpos x hx with ⟨h, ex⟩ | ⟨h, ex⟩ | ⟨i, hi, hxi, ex⟩
      · rw [ex] at tx
        have := hT x h
        omega
      · omega
      · rw [ex] at tx
        have := T2 i k (by omega) (by omega) ((h1' i hi).mpr (by omega)) (by omega)
        omega

end A022558H3


-- ===== H3_coreF_K3 =====

/-! The structural lemmas `cfG0` and `cfK` for the growth step. -/

namespace A022558H3

open A022558C Classical

lemma cf_std_len (D : List ℕ) : (std D).length = D.length := by simp [std]

lemma cf_std_get (D : List ℕ) (i : ℕ) (hi : i < D.length) :
    (std D)[i]'(by rw [cf_std_len]; exact hi) = cfRk D D[i] := by
  simp only [cf_std_eq', List.getElem_map]

lemma cf_nAbove_eq {ρ : List ℕ} {a : ℕ} (han : a ≤ ρ.length) :
    nAbove (ρ.take a) ρ = (ρ.drop a).countP (fun y => decide (∃ x ∈ ρ.take a, x < y)) := by
  unfold nAbove
  rw [List.length_take, min_eq_left han]

lemma cf_nTop_eq {ρ : List ℕ} {a : ℕ} (han : a ≤ ρ.length) :
    nTop (ρ.take a) ρ = (ρ.drop a).countP (fun y => decide (∀ x ∈ ρ.take a, x < y)) := by
  unfold nTop
  rw [List.length_take, min_eq_left han]

lemma cf_getD {ρ : List ℕ} {c : ℕ} (hc : c < ρ.length) : ρ.getD c 0 = ρ[c] := by
  simp [List.getD, hc]

lemma cf_take_ex {ρ : List ℕ} {a : ℕ} (han : a ≤ ρ.length) (y : ℕ) :
    (∃ x ∈ ρ.take a, x < y) ↔ ∃ c, c < a ∧ ρ.getD c 0 < y := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨c, hc, rfl⟩ := (cf_mem_take han).mp hx
    exact ⟨c, hc, by rw [cf_getD (by omega)]; exact hxy⟩
  · rintro ⟨c, hc, hcy⟩
    rw [cf_getD (by omega)] at hcy
    exact ⟨ρ[c], (cf_mem_take han).mpr ⟨c, hc, rfl⟩, hcy⟩

lemma cf_take_all {ρ : List ℕ} {a : ℕ} (han : a ≤ ρ.length) (y : ℕ) :
    (∀ x ∈ ρ.take a, x < y) ↔ ∀ c, c < a → ρ.getD c 0 < y := by
  constructor
  · intro h c hc
    rw [cf_getD (by omega)]
    exact h _ ((cf_mem_take han).mpr ⟨c, hc, rfl⟩)
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := (cf_mem_take han).mp hx
    have := h c hc
    rwa [cf_getD (by omega)] at this

lemma cf_top_cnt {n a j : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (han : a ≤ ρ.length) (hj : j ≤ n)
    (hT : ∀ c, c < a → ρ.getD c 0 + j < n) :
    (ρ.drop a).countP (fun y => decide (n ≤ y + j)) = j := by
  have c1 := cf_count_ge hρ (n - j)
  have e : ρ.countP (fun y => decide (n ≤ y + j)) = ρ.countP (fun y => decide (n - j ≤ y)) := by
    apply List.countP_congr
    intro y _
    simp only [decide_eq_true_eq]
    omega
  have e2 : ρ.countP (fun y => decide (n ≤ y + j)) =
      (ρ.take a).countP (fun y => decide (n ≤ y + j)) +
        (ρ.drop a).countP (fun y => decide (n ≤ y + j)) := by
    rw [← List.countP_append, List.take_append_drop]
  have z : (ρ.take a).countP (fun y => decide (n ≤ y + j)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := (cf_mem_take han).mp hx
    have := hT c hc
    rw [cf_getD (by omega)] at this
    simp only [decide_eq_true_eq]
    omega
  omega

/-- (growth, empty block) -/
lemma cfG0 {n r j : ℕ} {τ : List ℕ} (hτ : τ ∈ Perms n) :
    (InC (eins τ 0) ∧ BotExp (r + 1) (eins τ 0) ∧ Exposed j (eins τ 0) ∅ ∧
        BT (r + 1) j (eins τ 0)) ↔
      (InC τ ∧ BotExp r τ ∧ Exposed j τ ∅ ∧ BT r j τ) := by
  have hlen := cf_len hτ
  have hLπ : (eins τ 0).length = n + 1 := by rw [eins_length (Nat.zero_le _), hlen]
  have h0 : (eins τ 0)[0]'(by omega) = 0 := eins_eq (Nat.zero_le _)
  have hs : ∀ i (hi : i < n), (eins τ 0)[i + 1]'(by omega) = τ[i]'(by omega) + 1 := by
    intro i hi
    rw [eins_gt (Nat.zero_le _) (by omega) (by omega)]
    simp
  have hpos : ∀ x (hx : x < (eins τ 0).length), (x = 0 ∧ (eins τ 0)[x] = 0) ∨
      ∃ i, ∃ hi : i < n, x = i + 1 ∧ (eins τ 0)[x] = τ[i]'(by omega) + 1 := by
    intro x hx
    rcases x with _ | y
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr ⟨y, by omega, rfl, hs y (by omega)⟩
  constructor
  · rintro ⟨hC, ⟨B0, B1, B2⟩, E1, T1⟩
    have hjn : j ≤ n := by
      by_contra h
      have := T1 0 0 (by omega) (by omega) (by rw [h0]; omega) (by rw [h0]; omega)
      omega
    refine ⟨(ec_inC_eins_zero τ).mp hC, ⟨by omega, ?_, ?_⟩,
      ec_exposed_of_eins (Nat.zero_le _) (by omega) E1, ?_⟩
    · intro i k hi hk hik ti tk
      have := B1 (i + 1) (k + 1) (by omega) (by omega) (by omega)
        (by rw [hs i (by omega)]; omega) (by rw [hs k (by omega)]; omega)
      rw [hs i (by omega), hs k (by omega)] at this
      omega
    · rintro ⟨c, j0, e, i, hc, hj0, he, hi, hcj, hje, hei, tj, ti, tc, te, hce⟩
      exact B2 ⟨c + 1, j0 + 1, e + 1, i + 1, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by rw [hs j0 (by omega)]; omega, by rw [hs i (by omega)]; omega,
        by rw [hs c (by omega)]; omega, by rw [hs e (by omega)]; omega,
        by rw [hs c (by omega), hs e (by omega)]; omega⟩
    · intro i k hi hk ti tk
      have := T1 (i + 1) (k + 1) (by omega) (by omega) (by rw [hs i (by omega)]; omega)
        (by rw [hs k (by omega)]; omega)
      omega
  · rintro ⟨hC, ⟨B0, B1, B2⟩, E1, T1⟩
    have hjn := E1.1
    refine ⟨(ec_inC_eins_zero τ).mpr hC, ⟨by omega, ?_, ?_⟩,
      ec_exposed_eins_of (Nat.zero_le _) hjn (NS_zero j τ) E1, ?_⟩
    · intro x y hx hy hxy tx ty
      rcases hpos x hx with ⟨h, ex⟩ | ⟨i, hi, hxi, ex⟩
      · rcases hpos y hy with ⟨h', ey⟩ | ⟨k, hk, hyk, ey⟩
        · omega
        · rw [ex, ey]; omega
      · rcases hpos y hy with ⟨h', ey⟩ | ⟨k, hk, hyk, ey⟩
        · omega
        · rw [ex] at tx ⊢
          rw [ey] at ty ⊢
          have := B1 i k (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
    · rintro ⟨c, j0, e, i, hc, hj0, he, hi, hcj, hje, hei, tj, ti, tc, te, hce⟩
      rcases hpos c hc with ⟨h, ec⟩ | ⟨c', hc', hcc, ec⟩
      · rw [ec] at tc; omega
      rcases hpos j0 hj0 with ⟨h, _⟩ | ⟨j', hj', hjj, ej⟩
      · omega
      rcases hpos e he with ⟨h, _⟩ | ⟨e', he', hee, ee⟩
      · omega
      rcases hpos i hi with ⟨h, _⟩ | ⟨i', hi', hii, ei⟩
      · omega
      rw [ec] at tc hce
      rw [ej] at tj
      rw [ee] at te hce
      rw [ei] at ti
      exact B2 ⟨c', j', e', i', by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro x y hx hy tx ty
      rcases hpos y hy with ⟨h', ey⟩ | ⟨k, hk, hyk, ey⟩
      · rw [ey] at ty; omega
      rcases hpos x hx with ⟨h, ex⟩ | ⟨i, hi, hxi, ex⟩
      · omega
      · rw [ex] at tx
        rw [ey] at ty
        have := T1 i k (by omega) (by omega) (by omega) (by omega)
        omega

/-- (growth, nonempty block) structural characterization -/
lemma cfK {n a r j : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (ha : 1 ≤ a) (han : a ≤ n)
    (hC : InC (eins ρ a))
    (hE : Exposed (nAbove (ρ.take a) ρ) (std (ρ.drop a)) ∅) :
    (BotExp (r + 1) (eins ρ a) ∧ Exposed j (eins ρ a) ∅ ∧ BT (r + 1) j (eins ρ a)) ↔
      (BotExp r (std (ρ.drop a)) ∧ BT r (nAbove (ρ.take a) ρ) (std (ρ.drop a)) ∧
        j ≤ nTop (ρ.take a) ρ) := by
  have hlen := cf_len hρ
  have han' : a ≤ ρ.length := by omega
  have hDn : (ρ.drop a).Nodup := (cf_nodup hρ).sublist (List.drop_sublist a ρ)
  have hLD : (ρ.drop a).length = n - a := by simp [hlen]
  have hLS : (std (ρ.drop a)).length = n - a := by rw [cf_std_len, hLD]
  have hLπ : (eins ρ a).length = n + 1 := by rw [eins_length han', hlen]
  have hS : ∀ i (hi : i < n - a), (std (ρ.drop a))[i]'(by omega) =
      cfRk (ρ.drop a) ((ρ.drop a)[i]'(by omega)) := fun i hi => cf_std_get _ i (by omega)
  have gen : ∀ (X : ℕ) (P : Prop), ((ρ.drop a).length ≤ X ↔ P) → (n - a ≤ X ↔ P) :=
    fun X P h => by rw [← hLD]; exact h
  have hq := cf_nAbove_eq han'
  have ht := cf_nTop_eq han'
  have H2 : ∀ i (hi : i < n - a), n - a ≤ (std (ρ.drop a))[i]'(by omega) + nAbove (ρ.take a) ρ ↔
      ∃ c, c < a ∧ ρ.getD c 0 < (ρ.drop a)[i]'(by omega) := by
    intro i hi
    have := cf_rk_up (D := ρ.drop a) (fun y => decide (∃ x ∈ ρ.take a, x < y))
      (fun x y hxy hx => by
        simp only [decide_eq_true_eq] at hx ⊢
        obtain ⟨z, hz, hzx⟩ := hx
        exact ⟨z, hz, by omega⟩) (List.getElem_mem (by omega : i < (ρ.drop a).length))
    rw [hS i hi, hq, ← cf_take_ex han']
    simp only [decide_eq_true_eq] at this
    exact gen _ _ this
  refine cfK_skel (T := fun c => ρ.getD c 0) hLπ hLD hLS (by omega) ha ?_ ?_ ?_ ?_ H2 ?_ ?_ ?_ ?_
    ?_ ?_ hE ?_
  · intro c hc
    rw [eins_lt han' hc, cf_getD (by omega)]
  · exact eins_eq han'
  · intro i hi
    rw [eins_gt han' (by omega) (by omega)]
    simp only [List.getElem_drop, show a + 1 + i - 1 = a + i by omega]
  · intro i k hi hk
    rw [hS i hi, hS k hk]
    exact (cf_rk_strictMonoOn (ρ.drop a)).lt_iff_lt (List.getElem_mem _) (List.getElem_mem _)
  · intro i hi
    have := cf_rk_up (D := ρ.drop a) (fun y => decide (∀ x ∈ ρ.take a, x < y))
      (fun x y hxy hx => by
        simp only [decide_eq_true_eq] at hx ⊢
        intro z hz
        have := hx z hz
        omega) (List.getElem_mem (by omega : i < (ρ.drop a).length))
    rw [hS i hi, ht, ← cf_take_all han']
    simp only [decide_eq_true_eq] at this
    exact gen _ _ this
  · rw [hq, ht]
    apply List.countP_mono_left
    intro y _ hy
    simp only [decide_eq_true_eq] at hy ⊢
    exact ⟨ρ[0], (cf_mem_take han').mpr ⟨0, by omega, rfl⟩,
      hy _ ((cf_mem_take han').mpr ⟨0, by omega, rfl⟩)⟩
  · rw [hq, ← hLD]
    exact List.countP_le_length
  · intro hT hr
    have hmem : ∀ v < r, v ∈ ρ.drop a := by
      intro v hv
      have hvρ : v ∈ ρ := (mem_Perms.mp hρ).mem_iff.mpr (List.mem_range.mpr (by omega))
      rw [← List.take_append_drop a ρ, List.mem_append] at hvρ
      rcases hvρ with h | h
      · obtain ⟨c, hc, rfl⟩ := (cf_mem_take han').mp h
        have := hT c hc
        rw [cf_getD (by omega)] at this
        omega
      · exact h
    have hle := (List.subperm_of_subset List.nodup_range
      (fun z hz => hmem z (List.mem_range.mp hz))).length_le
    rw [List.length_range, hLD] at hle
    refine ⟨hle, fun i hi => ?_⟩
    rw [hS i hi]
    exact cf_rk_small hmem hDn
  · intro hjt
    have hTj : ∀ c, c < a → ρ.getD c 0 + j < n := by
      intro c hc
      have hcl : c < ρ.length := by omega
      rw [cf_getD hcl]
      have c1 := cf_count_ge hρ (ρ[c] + 1)
      have c2 : nTop (ρ.take a) ρ ≤ ρ.countP (fun y => decide (ρ[c] + 1 ≤ y)) := by
        rw [ht]
        refine le_trans (List.countP_mono_left ?_) ((List.drop_sublist a ρ).countP_le)
        intro y _ hy
        simp only [decide_eq_true_eq] at hy ⊢
        have := hy _ ((cf_mem_take han').mpr ⟨c, hc, rfl⟩)
        omega
      have := cf_lt hρ c hcl
      omega
    refine ⟨hTj, fun i hi => ?_⟩
    have hjn : j ≤ n := by
      have : nTop (ρ.take a) ρ ≤ (ρ.drop a).length := by
        rw [ht]
        exact List.countP_le_length
      omega
    have cnt := cf_top_cnt hρ han' hjn hTj
    have := cf_rk_up (D := ρ.drop a) (fun y => decide (n ≤ y + j))
      (fun x y hxy hx => by
        simp only [decide_eq_true_eq] at hx ⊢
        omega) (List.getElem_mem (by omega : i < (ρ.drop a).length))
    rw [cnt] at this
    rw [hS i hi]
    simp only [decide_eq_true_eq] at this
    exact gen _ _ this
  · intro hjn hTj
    have cnt := cf_top_cnt hρ han' hjn hTj
    rw [ht]
    calc j = (ρ.drop a).countP (fun y => decide (n ≤ y + j)) := cnt.symm
      _ ≤ _ := by
        apply List.countP_mono_left
        intro y _ hy
        simp only [decide_eq_true_eq] at hy ⊢
        rw [cf_take_all han']
        intro c hc
        have := hTj c hc
        omega
  · intro hB hT2 c hc
    by_contra hlt
    have hcl : c < ρ.length := by omega
    rw [cf_getD hcl] at hlt
    have hrb : r ≤ n - a := by have := hB.1; omega
    have hSp : std (ρ.drop a) ∈ Perms (ρ.drop a).length := cf_std_perm hDn
    have hm : ρ[c] ∈ std (ρ.drop a) :=
      (mem_Perms.mp hSp).mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hm
    have hi' : i < n - a := by omega
    have hSi' := (hS i hi').symm.trans hSi
    have hle := cf_rk_le hDn ((ρ.drop a)[i]'(by omega))
    have hne : (ρ.drop a)[i]'(by omega) ≠ ρ[c] := by
      intro h
      rw [List.getElem_drop] at h
      have := cf_inj hρ (by omega) hcl h
      omega
    have h2 := (H2 i hi').mpr ⟨c, hc, by rw [cf_getD hcl]; omega⟩
    have := hT2 i i hi hi (by omega) (by omega)
    omega

end A022558H3


-- ===== H3_coreF_W =====

/-! (F2) `Wq q (m + 1) + cfX 1 (q - 1) m = cfX 0 (q - 1) m`: strip the terminal maximum. -/

namespace A022558H3

open A022558C Classical

/-- the last letter of an occurrence of `P1` or `P2` is below an earlier letter -/
lemma cf_last_lt {s : List ℕ} {x : ℕ} {P : List ℕ} (hP : P = P1 ∨ P = P2)
    (h : SameOrd (s ++ [x]) P) : ∃ c ∈ s, x < c := by
  have hlen := h.1
  rcases hP with rfl | rfl
  · simp [P1] at hlen
    have h32 := h.lt (i := 3) (j := 2) (by simp [P1]) (by simp [P1]) (by simp [P1])
    exact ⟨s[2], List.getElem_mem _, by simpa [List.getElem_append, hlen] using h32⟩
  · simp [P2] at hlen
    have h50 := h.lt (i := 5) (j := 0) (by simp [P2]) (by simp [P2]) (by simp [P2])
    exact ⟨s[0], List.getElem_mem _, by simpa [List.getElem_append, hlen] using h50⟩

/-- appending a maximum keeps `C` -/
lemma cf_inC_append_max {l : List ℕ} {x : ℕ} (hx : ∀ a ∈ l, a < x) :
    InC (l ++ [x]) ↔ InC l := by
  constructor
  · exact inC_of_sublist (List.sublist_append_left l [x])
  · rintro ⟨h1, h2⟩
    have key : ∀ P, P = P1 ∨ P = P2 → ¬ Occ P l → ¬ Occ P (l ++ [x]) := by
      rintro P hP hn ⟨s, hs, ho⟩
      rcases sublist_append_single hs with hs | ⟨s', rfl, hs'⟩
      · exact hn ⟨s, hs, ho⟩
      · obtain ⟨c, hc, hxc⟩ := cf_last_lt hP ho
        have := hx c (hs'.subset hc)
        omega
    exact ⟨key P1 (Or.inl rfl) h1, key P2 (Or.inr rfl) h2⟩

lemma cf_app_get {τ : List ℕ} {x i : ℕ} (hi : i < (τ ++ [x]).length) :
    (∃ h : i < τ.length, (τ ++ [x])[i] = τ[i]) ∨ (i = τ.length ∧ (τ ++ [x])[i] = x) := by
  by_cases h : i < τ.length
  · exact Or.inl ⟨h, List.getElem_append_left h⟩
  · have : i = τ.length := by simp at hi; omega
    subst this
    exact Or.inr ⟨rfl, by simp⟩

lemma cf_app_lt {τ : List ℕ} {x i : ℕ} (hi : i < τ.length) :
    (τ ++ [x])[i]'(by simp; omega) = τ[i] := List.getElem_append_left hi

lemma cf_app_last {τ : List ℕ} {x i : ℕ} (hi : i = τ.length) :
    (τ ++ [x])[i]'(by simp; omega) = x := by subst hi; simp

lemma cf_app_perm {m : ℕ} {τ : List ℕ} (hτ : τ ∈ Perms m) : τ ++ [m] ∈ Perms (m + 1) := by
  rw [mem_Perms] at hτ ⊢
  rw [List.range_succ]
  exact hτ.append_right _

lemma cf_perm_of_app {m : ℕ} {τ : List ℕ} (h : τ ++ [m] ∈ Perms (m + 1)) : τ ∈ Perms m := by
  have hp := (perm_range_iff _).mp (mem_Perms.mp h)
  rw [mem_Perms, perm_range_iff]
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simpa using h1, (List.nodup_append.mp h2).1, fun x hx => ?_⟩
  have := h3 x (List.mem_append_left _ hx)
  have hne : x ≠ m := by
    rintro rfl
    exact (List.nodup_append.mp h2).2.2 x hx x (by simp) rfl
  omega

/-- exposure and a terminal maximum -/
lemma cf_exposed_app {m q : ℕ} {τ : List ℕ} (hτ : τ ∈ Perms m) (hq : 1 ≤ q) :
    Exposed q (τ ++ [m]) ∅ ↔ Exposed (q - 1) τ ∅ := by
  have hlen := cf_len hτ
  have hL : (τ ++ [m]).length = m + 1 := by simp [hlen]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun i j hi hj hij ti tj => ?_, ?_⟩
    · have := (h2 i j (by omega) (by omega) hij (by rw [cf_app_lt hi]; omega)
        (by rw [cf_app_lt hj]; omega)).1
      rw [cf_app_lt hi, cf_app_lt hj] at this
      exact ⟨this, fun g hg => by simp at hg⟩
    · rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, ti, tj, te, tc, hec⟩
      refine h3 ⟨i, e, j, c, by omega, by omega, by omega, by omega, hie, hej, hjc, ?_, ?_, ?_, ?_,
        ?_⟩
      · rw [cf_app_lt hi]; omega
      · rw [cf_app_lt hj]; omega
      · rw [cf_app_lt he]; omega
      · rw [cf_app_lt hc]; omega
      · rw [cf_app_lt he, cf_app_lt hc]; exact hec
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun i j hi hj hij ti tj => ⟨?_, fun g hg => by simp at hg⟩, ?_⟩
    · rcases cf_app_get hi with ⟨hi', ei⟩ | ⟨hi', ei⟩
      · rcases cf_app_get hj with ⟨hj', ej⟩ | ⟨hj', ej⟩
        · rw [ei, ej]
          rw [ei] at ti
          rw [ej] at tj
          exact (h2 i j hi' hj' hij (by omega) (by omega)).1
        · rw [ei, ej]
          have := cf_lt hτ i hi'
          omega
      · omega
    · rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, hjc, ti, tj, te, tc, hec⟩
      rcases cf_app_get hc with ⟨hc', ec⟩ | ⟨hc', ec⟩
      · have hi' : i < τ.length := by omega
        have he' : e < τ.length := by omega
        have hj' : j < τ.length := by omega
        rw [cf_app_lt hi'] at ti
        rw [cf_app_lt hj'] at tj
        rw [cf_app_lt he'] at te hec
        rw [ec] at tc hec
        exact h3 ⟨i, e, j, c, hi', he', hj', hc', hie, hej, hjc, by omega, by omega, by omega,
          by omega, hec⟩
      · rw [ec] at tc
        omega

lemma cf_botExp_one {n : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (hn : 0 < n) : BotExp 1 l := by
  have hlen := cf_len hl
  have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < 1 → l[j] < 1 →
      False := by
    intro i j hi hj hij h1 h2
    have := cf_inj hl hi hj (by omega)
    omega
  refine ⟨by omega, fun i j hi hj hij h1 h2 => (key i j hi hj hij h1 h2).elim, ?_⟩
  rintro ⟨c, j, e, i, hc, hj, he, hi, hcj, hje, hei, tj, ti, -⟩
  exact key j i hj hi (by omega) tj ti

/-- in a split word with `q` exposed top letters the maximum is last -/
lemma cf_split_last {m q : ℕ} {l : List ℕ} (hl : l ∈ Perms (m + 1)) (hE : Exposed q l ∅)
    (hS : SplitMin q l) : ∃ τ, l = τ ++ [m] := by
  have hlen := cf_len hl
  obtain ⟨i, j, k, hi, hj, hk, hij, hjk, hj0, ti, tk⟩ := hS
  obtain ⟨h1, h2, h3⟩ := hE
  have hq1 : 1 ≤ q := by
    have := cf_lt hl i hi
    omega
  have hmem : m ∈ l := (mem_Perms.mp hl).mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨p, hp, hpm⟩ := List.mem_iff_getElem.mp hmem
  have hpm' : p = m := by
    by_contra hne
    have hpk : k ≤ p := by
      by_contra hlt
      have := (h2 p k hp hk (by omega) (by omega) tk).1
      have := cf_lt hl k hk
      omega
    have hc : m < l.length := by omega
    have hcne : l[m] ≠ m := by
      intro h
      exact hne (cf_inj hl hp hc (by omega))
    have hclt := cf_lt hl m hc
    have hc0 : l[m] ≠ 0 := by
      intro h
      have := cf_inj hl hj hc (by omega)
      omega
    have hctop : l[m] + q < l.length := by
      by_contra hh
      have := (h2 p m hp hc (by omega) (by omega) (by omega)).1
      omega
    have hjtop : l[j] + q < l.length := by
      by_contra hh
      have := (h2 i j hi hj hij ti (by omega)).1
      omega
    exact h3 ⟨i, j, p, m, hi, hj, hp, hc, hij, by omega, by omega, ti, by omega, hjtop, hctop,
      by omega⟩
  subst hpm'
  rcases List.eq_nil_or_concat l with h | ⟨τ, x, h⟩
  · subst h; simp at hlen
  · refine ⟨τ, ?_⟩
    rw [List.concat_eq_append] at h
    subst h
    have hτ : τ.length = p := by simpa using hlen
    rw [cf_app_last hτ.symm] at hpm
    rw [hpm]

/-- (F2) -/
theorem cfX_F2 (q m : ℕ) (hq : 1 ≤ q) : Wq q (m + 1) + cfX 1 (q - 1) m = cfX 0 (q - 1) m := by
  set A := (Perms m).filter (fun l => InC l ∧ Exposed (q - 1) l ∅) with hA
  have e0 : cfX 0 (q - 1) m = A.card := by
    unfold cfX
    congr 1
    apply Finset.filter_congr
    intro l _
    simp only [cf_botExp_zero, cf_BT_zero, true_and, and_true]
  have e1 : cfX 1 (q - 1) m = (A.filter (fun l => BotExp 1 l ∧ BT 1 (q - 1) l)).card := by
    unfold cfX
    rw [hA, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro l _
    tauto
  have e2 : Wq q (m + 1) = (A.filter (fun l => ¬ (BotExp 1 l ∧ BT 1 (q - 1) l))).card := by
    rcases eq_or_ne q (m + 1) with rfl | hne
    · have hW : ((Perms (m + 1)).filter
          (fun l => InC l ∧ m + 1 ≤ expo l ∅ ∧ SplitMin (m + 1) l)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro l hl ⟨-, hq', i, j, k, hi, hj, hk, hij, -, hj0, -⟩
        have hlen := cf_len hl
        have hE := (ec_expo_iff hl ∅).mp hq'
        have := (hE.2.1 i j hi hj hij (by omega) (by omega)).1
        omega
      unfold Wq
      rw [hW, if_pos rfl, Finset.card_empty, zero_add]
      symm
      rw [Finset.card_eq_one]
      refine ⟨List.range m, ?_⟩
      ext l
      simp only [hA, Finset.mem_filter, Finset.mem_singleton, Nat.add_sub_cancel]
      constructor
      · rintro ⟨⟨hl, -, hE⟩, -⟩
        exact ec_exposed_full hl hE
      · rintro rfl
        refine ⟨⟨ec_range_perm m, ec_range_inC m, ec_range_exposed m⟩, ?_⟩
        rintro ⟨hb, ht⟩
        have hm : 0 < m := by have := hb.1; simp at this; omega
        have := ht 0 0 (by simpa using hm) (by simpa using hm) (by simp) (by simp)
        omega
    · unfold Wq
      rw [if_neg (by omega), add_zero]
      symm
      apply Finset.card_bij (fun τ _ => τ ++ [m])
      · intro τ hτ
        simp only [hA, Finset.mem_filter] at hτ ⊢
        obtain ⟨⟨hp, hC, hE⟩, hn⟩ := hτ
        have hlen := cf_len hp
        have hp' := cf_app_perm hp
        have hE' := (cf_exposed_app hp hq).mpr hE
        refine ⟨hp', (cf_inC_append_max (fun a ha =>
          ((perm_range_iff τ).mp (mem_Perms.mp hp)).2.2 a ha)).mpr hC,
          (ec_expo_iff hp' ∅).mpr hE', ?_⟩
        have hm : 0 < m := by
          by_contra h0
          have := hE.1
          omega
        have hnb : ¬ BT 1 (q - 1) τ := fun hb => hn ⟨cf_botExp_one hp hm, hb⟩
        unfold BT at hnb
        simp only [not_forall] at hnb
        obtain ⟨i, k, hi, hk, ti, tk, hki⟩ := hnb
        have hik : k ≠ i := by
          rintro rfl
          have := hE.1
          omega
        have hL : (τ ++ [m]).length = m + 1 := by simp [hlen]
        refine ⟨k, i, m, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
        · rw [cf_app_lt hi]; omega
        · rw [cf_app_lt hk]; omega
        · rw [cf_app_last hlen.symm]; omega
      · intro τ _ τ' _ h
        exact List.append_cancel_right h
      · intro l hl
        simp only [Finset.mem_filter] at hl
        obtain ⟨hp, hC, hq', hS⟩ := hl
        have hE := (ec_expo_iff hp ∅).mp hq'
        obtain ⟨τ, rfl⟩ := cf_split_last hp hE hS
        have hτ := cf_perm_of_app hp
        have hlen := cf_len hτ
        refine ⟨τ, ?_, rfl⟩
        simp only [hA, Finset.mem_filter]
        have hEτ := (cf_exposed_app hτ hq).mp hE
        refine ⟨⟨hτ, inC_of_sublist (List.sublist_append_left τ [m]) hC, hEτ⟩, ?_⟩
        rintro ⟨-, hb⟩
        obtain ⟨i, j, k, hi, hj, hk, hij, hjk, hj0, ti, tk⟩ := hS
        have hL : (τ ++ [m]).length = m + 1 := by simp [hlen]
        have hj' : j < τ.length := by omega
        have hi' : i < τ.length := by omega
        rw [cf_app_lt hj'] at hj0
        rw [cf_app_lt hi'] at ti
        have := hb j i hj' hi' (by omega) (by omega)
        omega
  rw [e0, e1, e2, add_comm]
  exact Finset.card_filter_add_card_filter_not _

end A022558H3

-- ===== H3_coreF_alg =====

/-!
Algebraic part of the PDF route to `core_star` (Lemma 2, geometric law), in finite form.

An abstract two-index family `x r j n` (rank `r`, state at least `j`, length `n`) that is
symmetric in `(r, j)` and satisfies a growth recursion with fixed coefficients `v a i` is
multiplicative: `A r j * A r' j' = A 0 0 * A (r + r') (j + j')`.  The PDF's fixed-point
functional is replaced by an induction on the degree.
-/

namespace A022558H3

open PowerSeries

/-- agreement of coefficients below degree `n` -/
def cfE (n : ℕ) (f g : PowerSeries ℤ) : Prop := ∀ k < n, coeff k f = coeff k g

lemma cfE_refl (n : ℕ) (f : PowerSeries ℤ) : cfE n f f := fun _ _ => rfl

lemma cfE_of_eq {n : ℕ} {f g : PowerSeries ℤ} (h : f = g) : cfE n f g := h ▸ cfE_refl n f

lemma cfE.symm {n : ℕ} {f g : PowerSeries ℤ} (h : cfE n f g) : cfE n g f :=
  fun k hk => (h k hk).symm

lemma cfE.trans {n : ℕ} {f g h : PowerSeries ℤ} (h1 : cfE n f g) (h2 : cfE n g h) : cfE n f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

lemma cfE.mul_right {n : ℕ} {f g : PowerSeries ℤ} (h : cfE n f g) (u : PowerSeries ℤ) :
    cfE n (f * u) (g * u) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.1 (by omega)]

lemma cfE.mul_left {n : ℕ} {f g : PowerSeries ℤ} (h : cfE n f g) (u : PowerSeries ℤ) :
    cfE n (u * f) (u * g) := by
  rw [mul_comm u f, mul_comm u g]
  exact h.mul_right u

lemma cfE_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, cfE n (f i) (g i)) : cfE n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k hk

lemma cfE.shift {n : ℕ} {f g : PowerSeries ℤ} (h : cfE n f g) : cfE (n + 1) (X * f) (X * g) := by
  intro k hk
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul]
    exact h k (by omega)

lemma cfE_ext {f g : PowerSeries ℤ} (h : ∀ n, cfE n f g) : f = g := by
  ext k
  exact h (k + 1) k (by omega)

section abstract

variable (x : ℕ → ℕ → ℕ → ℕ) (v : ℕ → ℕ → ℕ)

/-- the series of the family -/
noncomputable def cfA (r j : ℕ) : PowerSeries ℤ := mk (fun n => (x r j n : ℤ))

/-- the series of the growth coefficients -/
noncomputable def cfV (i : ℕ) : PowerSeries ℤ := mk (fun a => (v a i : ℤ))

variable (hsym : ∀ r j n, x r j n = x j r n)
  (hzero : ∀ r j n, n < j → x r j n = 0)
  (hgrow : ∀ r j n, x (r + 1) j (n + 1) =
    ∑ a ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), v a i * x r (j + i) (n - a))

include hsym hzero hgrow in
lemma cf_grow_series (r j M : ℕ) :
    cfE (M + 1) (cfA x (r + 1) j)
      (X * ∑ i ∈ Finset.range M, cfV v i * cfA x r (j + i)) := by
  intro k hk
  rcases k with _ | k
  · have : x (r + 1) j 0 = 0 := by rw [hsym]; exact hzero _ _ _ (by omega)
    simp [cfA, this]
  · rw [coeff_succ_X_mul, map_sum]
    simp only [cfA, cfV, coeff_mk]
    rw [hgrow]
    push_cast
    rw [Finset.sum_comm]
    have hsub : Finset.range (k + 1) ⊆ Finset.range M := by
      intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a (mk fun a => (v a i : ℤ)) * coeff b (mk fun n => (x r (j + i) n : ℤ)))]
      simp
    · intro i _ hi
      simp only [Finset.mem_range, not_lt] at hi
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      simp only [coeff_mk]
      rw [hzero r (j + i) p.2 (by omega)]
      simp

include hsym hzero hgrow in
/-- multiplicativity below every degree -/
lemma cf_mult_aux (n : ℕ) : ∀ r j r' j',
    cfE n (cfA x r j * cfA x r' j') (cfA x 0 0 * cfA x (r + r') (j + j')) := by
  induction n with
  | zero => intro r j r' j' k hk; omega
  | succ n ih =>
    -- the case of positive first rank
    have pos : ∀ r j r' j', cfE (n + 1) (cfA x (r + 1) j * cfA x r' j')
        (cfA x 0 0 * cfA x (r + 1 + r') (j + j')) := by
      intro r j r' j'
      have g1 := (cf_grow_series x v hsym hzero hgrow r j n).mul_right (cfA x r' j')
      have e2 : r + 1 + r' = (r + r') + 1 := by omega
      have g2 := (cf_grow_series x v hsym hzero hgrow (r + r') (j + j') n).mul_left (cfA x 0 0)
      rw [e2]
      refine g1.trans (cfE.trans ?_ g2.symm)
      have l1 : X * (∑ i ∈ Finset.range n, cfV v i * cfA x r (j + i)) * cfA x r' j' =
          X * ∑ i ∈ Finset.range n, cfV v i * (cfA x r (j + i) * cfA x r' j') := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      have l2 : cfA x 0 0 * (X * ∑ i ∈ Finset.range n, cfV v i * cfA x (r + r') (j + j' + i)) =
          X * ∑ i ∈ Finset.range n, cfV v i * (cfA x 0 0 * cfA x (r + r') (j + i + j')) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j + j' + i = j + i + j' by omega]
        ring
      rw [l1, l2]
      refine cfE.shift (cfE_sum _ _ _ fun i _ => ?_)
      exact (ih r (j + i) r' j').mul_left _
    intro r j r' j'
    rcases r with _ | r
    · rcases r' with _ | r'
      · rcases Nat.eq_zero_or_pos (j + j') with h0 | h0
        · have hj : j = 0 := by omega
          have hj' : j' = 0 := by omega
          subst hj hj'
          exact cfE_refl _ _
        · have sy : ∀ a b, cfA x a b = cfA x b a := by
            intro a b; unfold cfA; congr 1; funext m; rw [hsym]
          rw [sy 0 j, sy 0 j', sy (0 + 0) (j + j')]
          rcases j with _ | j
          · rcases j' with _ | j'
            · omega
            · have := pos j' 0 0 0
              rw [mul_comm]
              simpa using this
          · have := pos j 0 j' 0
            simpa using this
      · have := pos r' j' 0 j
        rw [mul_comm]
        simpa [add_comm] using this
    · exact pos r j r' j'

include hsym hzero hgrow in
theorem cf_mult (r j r' j' : ℕ) :
    cfA x r j * cfA x r' j' = cfA x 0 0 * cfA x (r + r') (j + j') :=
  cfE_ext fun n => cf_mult_aux x v hsym hzero hgrow n r j r' j'

include hsym hzero hgrow in
theorem cf_collapse (h00 : x 0 0 0 = 1) (r j : ℕ) : cfA x r j = cfA x 0 (r + j) := by
  have hB : cfA x 0 0 ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [cfA, h00] at this
  apply mul_left_cancel₀ hB
  have h1 := cf_mult x v hsym hzero hgrow r 0 0 j
  have h2 := cf_mult x v hsym hzero hgrow 0 r 0 j
  have sy : cfA x r 0 = cfA x 0 r := by
    unfold cfA; congr 1; funext m; rw [hsym]
  simp only [add_zero, zero_add] at h1 h2
  rw [← h1, sy, h2]

include hsym hzero hgrow in
/-- the abstract form of `core_star` -/
theorem cf_core_abstract (w : ℕ → ℕ) (q : ℕ) (hq : 1 ≤ q)
    (h00 : ∀ n, x 0 0 n = x 0 1 n + if n = 0 then 1 else 0)
    (hw0 : w 0 = 0)
    (hw : ∀ m, w (m + 1) + x 1 (q - 1) m = x 0 (q - 1) m) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), x 0 1 i * w (N + 1 - i) = x 0 q N := by
  have h000 : x 0 0 0 = 1 := by
    have h := h00 0
    have hz := hzero 0 1 0 (by omega)
    simpa [hz] using h
  have hB : cfA x 0 0 = cfA x 0 1 + 1 := by
    ext n
    simp only [cfA, coeff_mk, map_add, coeff_one, h00 n]
    push_cast
    rfl
  have hW : (mk fun m => (w m : ℤ)) = X * (cfA x 0 (q - 1) - cfA x 1 (q - 1)) := by
    ext n
    rcases n with _ | n
    · simp [hw0]
    · rw [coeff_succ_X_mul]
      simp only [cfA, coeff_mk, map_sub]
      have := hw n
      omega
  have hc : cfA x 1 (q - 1) = cfA x 0 q := by
    rw [cf_collapse x v hsym hzero hgrow h000, show 1 + (q - 1) = q by omega]
  have hm := cf_mult x v hsym hzero hgrow 0 1 0 (q - 1)
  rw [show 1 + (q - 1) = q by omega] at hm
  simp only [add_zero] at hm
  have key : cfA x 0 1 * (mk fun m => (w m : ℤ)) = X * cfA x 0 q := by
    rw [hW, hc]
    rw [hB] at hm
    linear_combination X * hm
  have hk := congrArg (coeff (N + 1)) key
  rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (cfA x 0 1) * coeff b (mk fun m => (w m : ℤ))), Finset.sum_range_succ] at hk
  simp only [cfA, coeff_mk, Nat.sub_self, hw0] at hk
  have hk' : ((∑ i ∈ Finset.range (N + 1), x 0 1 i * w (N + 1 - i) : ℕ) : ℤ) = (x 0 q N : ℤ) := by
    push_cast
    simpa using hk
  exact_mod_cast hk'

end abstract

end A022558H3


-- ===== H3_coreF_rc =====

/-! Reverse-complement symmetry `cfX r j n = cfX j r n`. -/

namespace A022558H3

open A022558C Classical

/-- reverse-complement of a word -/
def cfRc (l : List ℕ) : List ℕ := l.reverse.map (fun x => l.length - 1 - x)

lemma cfRc_length (l : List ℕ) : (cfRc l).length = l.length := by simp [cfRc]

lemma cfRc_get {n : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (i : ℕ) (hi : i < n) :
    ∃ (h1 : i < (cfRc l).length) (h2 : n - 1 - i < l.length),
      l[n - 1 - i] < n ∧ (cfRc l)[i] = n - 1 - l[n - 1 - i] := by
  have hlen := cf_len hl
  refine ⟨by rw [cfRc_length]; omega, by omega, cf_lt hl _ _, ?_⟩
  simp only [cfRc, List.getElem_map, List.getElem_reverse, hlen]

lemma cfRc_perm {n : ℕ} {l : List ℕ} (hl : l ∈ Perms n) : cfRc l ∈ Perms n := by
  have hlen := cf_len hl
  rw [mem_Perms, perm_range_iff]
  refine ⟨by rw [cfRc_length, hlen], ?_, ?_⟩
  · unfold cfRc
    refine (List.nodup_reverse.mpr (cf_nodup hl)).map_on ?_
    intro x hx y hy hxy
    have hx' := ((perm_range_iff l).mp (mem_Perms.mp hl)).2.2 x (List.mem_reverse.mp hx)
    have hy' := ((perm_range_iff l).mp (mem_Perms.mp hl)).2.2 y (List.mem_reverse.mp hy)
    omega
  · intro x hx
    unfold cfRc at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := ((perm_range_iff l).mp (mem_Perms.mp hl)).2.2 y (List.mem_reverse.mp hy)
    omega

lemma cfRc_rc {n : ℕ} {l : List ℕ} (hl : l ∈ Perms n) : cfRc (cfRc l) = l := by
  have hlen := cf_len hl
  have hl' := cfRc_perm hl
  apply List.ext_getElem
  · rw [cfRc_length, cfRc_length]
  · intro i h1 h2
    obtain ⟨_, _, a1, a2⟩ := cfRc_get hl' i (by omega)
    obtain ⟨_, _, b1, b2⟩ := cfRc_get hl (n - 1 - i) (by omega)
    rw [a2, b2]
    have : n - 1 - (n - 1 - i) = i := by omega
    simp only [this] at b1 ⊢
    omega

lemma cfRc_inC {n : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (h : InC l) : InC (cfRc l) := by
  have hlt : ∀ x ∈ l, x < n := ((perm_range_iff l).mp (mem_Perms.mp hl)).2.2
  have hlen := cf_len hl
  rw [inC_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨a, b, c, d, hs, hba, had, hdc⟩
    unfold cfRc at hs
    obtain ⟨s', hs', hs⟩ := List.sublist_map_iff.mp hs
    match s', hs', hs with
    | [a', b', c', d'], hs', hs =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      have hr : [d', c', b', a'].Sublist l := by
        have := List.reverse_sublist.mpr hs'
        simpa using this
      have ha := hlt a' (hr.subset (by simp))
      have hb := hlt b' (hr.subset (by simp))
      have hc := hlt c' (hr.subset (by simp))
      have hd := hlt d' (hr.subset (by simp))
      exact h1 ⟨d', c', b', a', hr, by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d, e, f, hs, k1, k2, k3, k4, k5⟩
    unfold cfRc at hs
    obtain ⟨s', hs', hs⟩ := List.sublist_map_iff.mp hs
    match s', hs', hs with
    | [a', b', c', d', e', f'], hs', hs =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
      have hr : [f', e', d', c', b', a'].Sublist l := by
        have := List.reverse_sublist.mpr hs'
        simpa using this
      have ha := hlt a' (hr.subset (by simp))
      have hb := hlt b' (hr.subset (by simp))
      have hc := hlt c' (hr.subset (by simp))
      have hd := hlt d' (hr.subset (by simp))
      have he := hlt e' (hr.subset (by simp))
      have hf := hlt f' (hr.subset (by simp))
      exact h2 ⟨f', e', d', c', b', a', hr, by omega, by omega, by omega, by omega, by omega⟩

lemma cfRc_botExp {n r : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (h : Exposed r l ∅) :
    BotExp r (cfRc l) := by
  have hlen := cf_len hl
  have hL := cfRc_length l
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · intro i j hi hj hij ti tj
    obtain ⟨_, _, a1, a2⟩ := cfRc_get hl i (by omega)
    obtain ⟨_, _, b1, b2⟩ := cfRc_get hl j (by omega)
    rw [a2] at ti ⊢
    rw [b2] at tj ⊢
    have := (h2 (n - 1 - j) (n - 1 - i) (by omega) (by omega) (by omega) (by omega) (by omega)).1
    omega
  · rintro ⟨c, j, e, i, hc, hj, he, hi, hcj, hje, hei, tj, ti, tc, te, hce⟩
    obtain ⟨_, _, a1, a2⟩ := cfRc_get hl c (by omega)
    obtain ⟨_, _, b1, b2⟩ := cfRc_get hl j (by omega)
    obtain ⟨_, _, c1, c2⟩ := cfRc_get hl e (by omega)
    obtain ⟨_, _, d1, d2⟩ := cfRc_get hl i (by omega)
    rw [a2] at tc hce
    rw [b2] at tj
    rw [c2] at te hce
    rw [d2] at ti
    exact h3 ⟨n - 1 - i, n - 1 - e, n - 1 - j, n - 1 - c, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma cfRc_exposed {n j : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (h : BotExp j l) :
    Exposed j (cfRc l) ∅ := by
  have hlen := cf_len hl
  have hL := cfRc_length l
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · intro i k hi hk hik ti tk
    obtain ⟨_, _, a1, a2⟩ := cfRc_get hl i (by omega)
    obtain ⟨_, _, b1, b2⟩ := cfRc_get hl k (by omega)
    rw [a2] at ti ⊢
    rw [b2] at tk ⊢
    have := h2 (n - 1 - k) (n - 1 - i) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨by omega, fun g hg => by simp at hg⟩
  · rintro ⟨i, e, k, c, hi, he, hk, hc, hie, hek, hkc, ti, tk, te, tc, hec⟩
    obtain ⟨_, _, a1, a2⟩ := cfRc_get hl i (by omega)
    obtain ⟨_, _, b1, b2⟩ := cfRc_get hl e (by omega)
    obtain ⟨_, _, c1, c2⟩ := cfRc_get hl k (by omega)
    obtain ⟨_, _, d1, d2⟩ := cfRc_get hl c (by omega)
    rw [a2] at ti
    rw [b2] at te hec
    rw [c2] at tk
    rw [d2] at tc hec
    exact h3 ⟨n - 1 - c, n - 1 - k, n - 1 - e, n - 1 - i, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma cfRc_BT {n r j : ℕ} {l : List ℕ} (hl : l ∈ Perms n) (h : BT j r l) : BT r j (cfRc l) := by
  have hlen := cf_len hl
  have hL := cfRc_length l
  intro i k hi hk ti tk
  obtain ⟨_, _, a1, a2⟩ := cfRc_get hl i (by omega)
  obtain ⟨_, _, b1, b2⟩ := cfRc_get hl k (by omega)
  rw [a2] at ti
  rw [b2] at tk
  have := h (n - 1 - k) (n - 1 - i) (by omega) (by omega) (by omega) (by omega)
  omega

lemma cfX_le_symm (r j n : ℕ) : cfX r j n ≤ cfX j r n := by
  unfold cfX
  apply Finset.card_le_card_of_injOn cfRc
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
    obtain ⟨hp, h1, h2, h3, h4⟩ := hl
    exact ⟨cfRc_perm hp, cfRc_inC hp h1, cfRc_botExp hp h3, cfRc_exposed hp h2, cfRc_BT hp h4⟩
  · intro l hl l' hl' heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hl hl'
    rw [← cfRc_rc hl.1, ← cfRc_rc hl'.1, heq]

/-- (F3) reverse-complement symmetry -/
theorem cfX_symm (r j n : ℕ) : cfX r j n = cfX j r n :=
  le_antisymm (cfX_le_symm r j n) (cfX_le_symm j r n)

end A022558H3


-- ===== H3_coreF_asm =====

/-! Assembly of `core_star` from the growth identity (F4) for the family `cfX`. -/

namespace A022558H3

open A022558C Classical

lemma cf_Wq_zero (q : ℕ) (hq : 1 ≤ q) : Wq q 0 = 0 := by
  unfold Wq
  rw [if_neg (by omega), add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l hl ⟨-, -, i, j, k, hi, -⟩
  have := cf_len hl
  omega

/-- `core_star` from any growth identity with coefficients independent of `(r, j)` -/
theorem core_star_of_grow (v : ℕ → ℕ → ℕ)
    (hgrow : ∀ r j n, cfX (r + 1) j (n + 1) =
      ∑ a ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), v a i * cfX r (j + i) (n - a))
    (q N : ℕ) (hq : 1 ≤ q) :
    ∑ i ∈ Finset.range (N + 1), Sf 0 1 i * Wq q (N + 1 - i) = Sf 0 q N := by
  have h := cf_core_abstract cfX v cfX_symm cfX_zero hgrow (Wq q) q hq cfX_F5
    (cf_Wq_zero q hq) (fun m => cfX_F2 q m hq) N
  rw [cfX_F1 q N hq, ← h]
  exact Finset.sum_congr rfl fun i _ => by rw [cfX_F1 1 i le_rfl]

end A022558H3


-- ===== H3_coreM_A =====

/-!
Helper lemmas for the growth identity (F4) of the PDF route to `core_star`:
top-slot activity of an unmarked prefix, the unmarked case of the refined gluing count
(`joins_card_top'`), and exposure of the suffix letters placed above `min P` (K').
-/

namespace A022558H3

open A022558C Classical

/-! ### Small tools -/

lemma cm_nAbove_congr {π π' : List ℕ} (ρ : List ℕ) (h : π.length = π'.length) :
    nAbove π ρ = nAbove π' ρ := by
  unfold nAbove; rw [h]

lemma cm_nTop_congr {π π' : List ℕ} (ρ : List ℕ) (h : π.length = π'.length) :
    nTop π ρ = nTop π' ρ := by
  unfold nTop; rw [h]

lemma cm_nAbove_le (π ρ : List ℕ) : nAbove π ρ ≤ ρ.length - π.length := by
  unfold nAbove
  exact List.countP_le_length.trans (by simp)

lemma cm_nTop_le (π ρ : List ℕ) : nTop π ρ ≤ ρ.length - π.length := by
  unfold nTop
  exact List.countP_le_length.trans (by simp)

lemma cm_nTop_le_nAbove {π ρ : List ℕ} (h0 : 0 < π.length) (h1 : π.length ≤ ρ.length) :
    nTop π ρ ≤ nAbove π ρ := by
  unfold nTop nAbove
  apply List.countP_mono_left
  intro y _ hy
  simp only [decide_eq_true_eq] at hy ⊢
  have hlen : 0 < (ρ.take π.length).length := by rw [List.length_take]; omega
  exact ⟨(ρ.take π.length)[0], List.getElem_mem _, hy _ (List.getElem_mem _)⟩

lemma cm_std_take_perm {n a : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (han : a ≤ n) :
    std (ρ.take a) ∈ Perms a := by
  have hl := cf_len hρ
  have := cf_std_perm ((cf_nodup hρ).sublist (List.take_sublist a ρ))
  rwa [List.length_take_of_le (by omega)] at this

lemma cm_std_drop_perm {n : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (a : ℕ) :
    std (ρ.drop a) ∈ Perms (n - a) := by
  have hl := cf_len hρ
  have := cf_std_perm ((cf_nodup hρ).sublist (List.drop_sublist a ρ))
  rwa [List.length_drop, hl] at this

/-! ### The top slot of an unmarked prefix is active -/

/-- the last letter of an occurrence of `P1` or `P2` is below an earlier letter -/
lemma cm_last_lt {s : List ℕ} {x : ℕ} {P : List ℕ} (hP : P = P1 ∨ P = P2)
    (h : SameOrd (s ++ [x]) P) : ∃ c ∈ s, x < c := by
  have hlen := h.1
  rcases hP with rfl | rfl
  · simp [P1] at hlen
    have h32 := h.lt (i := 3) (j := 2) (by simp [P1]) (by simp [P1]) (by simp [P1])
    exact ⟨s[2], List.getElem_mem _, by simpa [List.getElem_append, hlen] using h32⟩
  · simp [P2] at hlen
    have h50 := h.lt (i := 5) (j := 0) (by simp [P2]) (by simp [P2]) (by simp [P2])
    exact ⟨s[0], List.getElem_mem _, by simpa [List.getElem_append, hlen] using h50⟩

/-- appending a maximum keeps `C` -/
lemma cm_inC_append_max {l : List ℕ} {x : ℕ} (hx : ∀ a ∈ l, a < x) :
    InC (l ++ [x]) ↔ InC l := by
  constructor
  · exact inC_of_sublist (List.sublist_append_left l [x])
  · rintro ⟨h1, h2⟩
    have key : ∀ P, P = P1 ∨ P = P2 → ¬ Occ P l → ¬ Occ P (l ++ [x]) := by
      rintro P hP hn ⟨s, hs, ho⟩
      rcases sublist_append_single hs with hs | ⟨s', rfl, hs'⟩
      · exact hn ⟨s, hs, ho⟩
      · obtain ⟨c, hc, hxc⟩ := cm_last_lt hP ho
        have := hx c (hs'.subset hc)
        omega
    exact ⟨key P1 (Or.inl rfl) h1, key P2 (Or.inr rfl) h2⟩

lemma cm_topActive {a : ℕ} {P : List ℕ} (hP : P ∈ Perms a) (ha : 0 < a) (hC : InC P) :
    TopActive P ∅ := by
  have hl := cf_len hP
  have hlt : ∀ x ∈ P, x < a := ((perm_range_iff P).mp (mem_Perms.mp hP)).2.2
  unfold TopActive
  have hmap : P.map (fun x => if P.length ≤ x then x + 1 else x) = P := by
    conv_rhs => rw [← List.map_id P]
    apply List.map_congr_left
    intro x hx
    have := hlt x hx
    rw [if_neg (by omega)]
    rfl
  have hins : insert P.length (∅ : Finset ℕ) = {P.length} := by simp
  rw [hmap, hins, ec_valid_single (by omega) (by simp)]
  have he : eins (P ++ [P.length]) P.length = (P.map (· + 1) ++ [0]) ++ [P.length + 1] := by
    simp [eins]
  rw [he, cm_inC_append_max (by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := hlt x hx
        omega
      · simp at hy
        omega),
    inC_append_iff (by simp), inC_map (fun x y hxy => by simpa using hxy)]
  exact hC

lemma cm_kslot_pos {a : ℕ} {P : List ℕ} (hP : P ∈ Perms a) (ha : 0 < a) (hC : InC P) :
    1 ≤ kslot P ∅ := by
  have hl := cf_len hP
  unfold kslot
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨P.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
    cm_topActive hP ha hC⟩⟩

/-! ### The two sides of a single cut -/

lemma cm_inC_parts {ρ : List ℕ} {a : ℕ} (h : InC (eins ρ a)) :
    InC (std (ρ.take a)) ∧ InC (std (ρ.drop a)) := by
  unfold eins at h
  have hf : StrictMono (fun x : ℕ => x + 1) := fun x y hxy => by simpa using hxy
  constructor
  · rw [cf_inC_std]
    exact (inC_map hf).mp (inC_of_sublist (List.sublist_append_left _ _) h)
  · rw [cf_inC_std]
    exact (inC_map hf).mp (inC_of_sublist
      ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)) h)

/-- the refined join count for unmarked words, with lengths made explicit -/
lemma cm_joinsQJ_eq {a b : ℕ} {P S : List ℕ} (hP : P ∈ Perms a) (hS : S ∈ Perms b) (q t : ℕ) :
    joinsQJ P ∅ S ∅ q t = ((Perms (a + b)).filter (fun ρ =>
      std (ρ.take a) = P ∧ std (ρ.drop a) = S ∧ Valid ρ {a} ∧
        nAbove (ρ.take a) ρ = q ∧ nTop (ρ.take a) ρ = t)).card := by
  have hPl := cf_len hP
  have hSl := cf_len hS
  unfold joinsQJ
  rw [hPl, hSl]
  congr 1
  apply Finset.filter_congr
  intro ρ hρ
  have hl := cf_len hρ
  have e1 : nAbove P ρ = nAbove (ρ.take a) ρ :=
    cm_nAbove_congr ρ (by rw [hPl, List.length_take_of_le (by omega)])
  have e2 : nTop P ρ = nTop (ρ.take a) ρ :=
    cm_nTop_congr ρ (by rw [hPl, List.length_take_of_le (by omega)])
  simp only [e1, e2, Finset.empty_union, Finset.image_empty, Finset.union_empty]

/-- (PDF Lemma 1 with the Section 2 refinement, unmarked words) -/
lemma cm_joinsQJ_formula {a b : ℕ} {P S : List ℕ} (hP : P ∈ Perms a) (hS : S ∈ Perms b)
    (ha : 0 < a) (hb : 0 < b) (q t : ℕ) :
    joinsQJ P ∅ S ∅ q t =
      if InC P ∧ InC S ∧ t ≤ q ∧ Exposed q S ∅ then Nat.multichoose (kslot P ∅ - 1) (q - t)
      else 0 := by
  have hPl := cf_len hP
  have hSl := cf_len hS
  by_cases hc : InC P ∧ InC S ∧ t ≤ q
  · obtain ⟨hCP, hCS, htq⟩ := hc
    rw [joins_card_top' P ∅ S ∅ (by rw [hPl]; exact hP) (Finset.empty_subset _)
      ((ec_valid_empty P).mpr hCP) (by omega) (by rw [hSl]; exact hS) (Finset.empty_subset _)
      ((ec_valid_empty S).mpr hCS) (by omega) (cm_topActive hP ha hCP) q t htq]
    by_cases hE : Exposed q S ∅
    · rw [if_pos ((ec_expo_iff hS ∅).mpr hE), if_pos ⟨hCP, hCS, htq, hE⟩]
    · rw [if_neg (fun h => hE ((ec_expo_iff hS ∅).mp h)), if_neg (fun h => hE h.2.2.2)]
  · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), cm_joinsQJ_eq hP hS, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ρ hρ ⟨h1, h2, h3, h4, h5⟩
    apply hc
    have hl := cf_len hρ
    have hI := (ec_valid_single ha (by omega)).mp h3
    obtain ⟨c1, c2⟩ := cm_inC_parts hI
    rw [h1] at c1
    rw [h2] at c2
    refine ⟨c1, c2, ?_⟩
    rw [← h4, ← h5]
    exact cm_nTop_le_nAbove (by rw [List.length_take_of_le (by omega)]; exact ha)
      (by rw [List.length_take]; omega)

/-- (K') in a valid single-cut word the suffix letters above `min P` are exposed -/
lemma cm_Kprime {n a : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (ha : 1 ≤ a) (han : a < n)
    (hC : InC (eins ρ a)) : Exposed (nAbove (ρ.take a) ρ) (std (ρ.drop a)) ∅ := by
  have hl := cf_len hρ
  have hP := cm_std_take_perm hρ (by omega : a ≤ n)
  have hS := cm_std_drop_perm hρ a
  have hmem : ρ ∈ (Perms (a + (n - a))).filter (fun ρ' =>
      std (ρ'.take a) = std (ρ.take a) ∧ std (ρ'.drop a) = std (ρ.drop a) ∧ Valid ρ' {a} ∧
        nAbove (ρ'.take a) ρ' = nAbove (ρ.take a) ρ ∧
        nTop (ρ'.take a) ρ' = nTop (ρ.take a) ρ) := by
    rw [Finset.mem_filter, show a + (n - a) = n by omega]
    exact ⟨hρ, rfl, rfl, (ec_valid_single (by omega) (by omega)).mpr hC, rfl, rfl⟩
  have hpos : 0 < joinsQJ (std (ρ.take a)) ∅ (std (ρ.drop a)) ∅ (nAbove (ρ.take a) ρ)
      (nTop (ρ.take a) ρ) := by
    rw [cm_joinsQJ_eq hP hS]
    exact Finset.card_pos.mpr ⟨ρ, hmem⟩
  rw [cm_joinsQJ_formula hP hS (by omega) (by omega)] at hpos
  by_contra hne
  rw [if_neg (fun h => hne h.2.2.2)] at hpos
  omega

end A022558H3


-- ===== H3_coreM_grow =====

/-!
(F4) Growth identity for the two-index family `cfX` (PDF Lemma 2, the transition
`M_{r+1} = V(D) M_r`): a word of rank `r + 1` is `P · min · S` with `P` a possibly empty member
of `C` and `S` a word of rank `r`; the letters of `S` above `min P` are exposed and occupy
active slots of `P` (Lemma 1), and the new state is the number of uses of the top slot.
-/

namespace A022558H3

open A022558C Classical

/-- growth coefficients: the `x^a z^i`-coefficient of `V(z) = 1 + ∑_P x^|P| (1 - z)^(-k(P))` -/
noncomputable def cmV (a i : ℕ) : ℕ :=
  if a = 0 then (if i = 0 then 1 else 0)
  else ∑ P ∈ (Perms a).filter (fun l => InC l), Nat.multichoose (kslot P ∅) i

/-! ### Words by the position of their minimum -/

lemma cm_sum_pos (r j n : ℕ) :
    cfX (r + 1) j (n + 1) = ∑ p ∈ Finset.range (n + 1),
      ((Perms n).filter (fun τ => InC (eins τ p) ∧ BotExp (r + 1) (eins τ p) ∧
        Exposed j (eins τ p) ∅ ∧ BT (r + 1) j (eins τ p))).card := by
  unfold cfX
  rw [← ec_card_eins n (fun l => InC l ∧ BotExp (r + 1) l ∧ Exposed j l ∅ ∧ BT (r + 1) j l),
    ec_card_prod_sum (Perms n) n (fun τ p => InC (eins τ p) ∧ BotExp (r + 1) (eins τ p) ∧
      Exposed j (eins τ p) ∅ ∧ BT (r + 1) j (eins τ p))]

/-! ### Minimum first: `P` empty -/

lemma cm_case_zero (r j n : ℕ) :
    ((Perms n).filter (fun τ => InC (eins τ 0) ∧ BotExp (r + 1) (eins τ 0) ∧
        Exposed j (eins τ 0) ∅ ∧ BT (r + 1) j (eins τ 0))).card = cfX r j n := by
  unfold cfX
  congr 1
  exact Finset.filter_congr (fun τ hτ => cfG0 hτ)

lemma cm_rhs_zero (r j n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), cmV 0 i * cfX r (j + i) (n - 0) = cfX r j n := by
  rw [Finset.sum_eq_single 0]
  · simp [cmV]
  · intro i _ hi
    simp [cmV, hi]
  · intro h
    simp at h

/-! ### Minimum last: `S` empty -/

lemma cm_cfX_len_zero (r q : ℕ) : cfX r q 0 = if r = 0 ∧ q = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [cfX_F5, cfX_zero 0 1 0 (by omega)]
      simp
    · rw [if_neg (by omega)]
      unfold cfX
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro l hl ⟨-, hb, -⟩
      have := hb.1
      rw [cf_len hl] at this
      omega
  · rw [cfX_zero r q 0 hq, if_neg (by omega)]

lemma cm_case_last (r j n : ℕ) (hn : 1 ≤ n) :
    ((Perms n).filter (fun τ => InC (eins τ n) ∧ BotExp (r + 1) (eins τ n) ∧
        Exposed j (eins τ n) ∅ ∧ BT (r + 1) j (eins τ n))).card =
      if r = 0 ∧ j = 0 then ((Perms n).filter (fun l => InC l)).card else 0 := by
  have h00 : ([] : List ℕ) ∈ Perms 0 := by simpa using ec_range_perm 0
  have hE0 : Exposed 0 ([] : List ℕ) ∅ := ec_exposed_zero h00 ∅
  have key : ∀ τ ∈ Perms n, (InC (eins τ n) ∧ BotExp (r + 1) (eins τ n) ∧
      Exposed j (eins τ n) ∅ ∧ BT (r + 1) j (eins τ n)) ↔ (InC τ ∧ (r = 0 ∧ j = 0)) := by
    intro τ hτ
    have hl := cf_len hτ
    have hd : τ.drop n = [] := by rw [List.drop_eq_nil_iff]; omega
    have hnA : nAbove (τ.take n) τ = 0 := by
      have := cm_nAbove_le (τ.take n) τ
      rw [List.length_take_of_le (by omega)] at this
      omega
    have hnT : nTop (τ.take n) τ = 0 := by
      have := cm_nTop_le (τ.take n) τ
      rw [List.length_take_of_le (by omega)] at this
      omega
    have hstd : std (τ.drop n) = [] := by rw [hd]; rfl
    have hI : InC (eins τ n) ↔ InC τ := by
      have := ec_inC_eins_len τ
      rwa [hl] at this
    constructor
    · rintro ⟨hC, h⟩
      have h' := (cfK hτ hn le_rfl hC (by rw [hnA, hstd]; exact hE0)).mp h
      rw [hstd, hnT] at h'
      obtain ⟨hb, -, hj⟩ := h'
      have hr := hb.1
      simp only [List.length_nil] at hr
      exact ⟨hI.mp hC, by omega, by omega⟩
    · rintro ⟨hC, rfl, rfl⟩
      have hC' := hI.mpr hC
      refine ⟨hC', (cfK hτ hn le_rfl hC' (by rw [hnA, hstd]; exact hE0)).mpr ?_⟩
      rw [hstd, hnT]
      exact ⟨cf_botExp_zero _, cf_BT_zero _ _, le_rfl⟩
  rw [Finset.filter_congr key]
  by_cases h : r = 0 ∧ j = 0
  · rw [if_pos h]
    congr 1
    apply Finset.filter_congr
    intro τ _
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, h⟩⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hh
    exact h hh.2

lemma cm_rhs_last (r j n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), cmV n i * cfX r (j + i) (n - n) =
      if r = 0 ∧ j = 0 then ((Perms n).filter (fun l => InC l)).card else 0 := by
  rw [Nat.sub_self, Finset.sum_eq_single 0]
  · rw [cm_cfX_len_zero, Nat.add_zero]
    unfold cmV
    rw [if_neg (show ¬ n = 0 by omega)]
    simp only [Nat.multichoose_zero_right, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases h : r = 0 ∧ j = 0
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  · intro i _ hi
    rw [cm_cfX_len_zero, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-! ### Minimum inside: fibering over the data of the join -/

/-- the data of a join: prefix pattern, number of suffix letters above `min P`, number of
suffix letters above `max P`, suffix pattern -/
noncomputable def cmF (a : ℕ) (ρ : List ℕ) : List ℕ × ℕ × ℕ × List ℕ :=
  (std (ρ.take a), nAbove (ρ.take a) ρ, nTop (ρ.take a) ρ, std (ρ.drop a))

lemma cm_mid_iff {r j n a : ℕ} {ρ : List ℕ} (hρ : ρ ∈ Perms n) (ha : 1 ≤ a) (han : a < n) :
    (InC (eins ρ a) ∧ BotExp (r + 1) (eins ρ a) ∧ Exposed j (eins ρ a) ∅ ∧
      BT (r + 1) j (eins ρ a)) ↔
      (Valid ρ {a} ∧ BotExp r (std (ρ.drop a)) ∧
        BT r (nAbove (ρ.take a) ρ) (std (ρ.drop a)) ∧ j ≤ nTop (ρ.take a) ρ) := by
  have hl := cf_len hρ
  rw [ec_valid_single (by omega) (by omega)]
  constructor
  · rintro ⟨hC, h⟩
    exact ⟨hC, (cfK hρ ha (by omega) hC (cm_Kprime hρ ha han hC)).mp h⟩
  · rintro ⟨hC, h⟩
    exact ⟨hC, (cfK hρ ha (by omega) hC (cm_Kprime hρ ha han hC)).mpr h⟩

lemma cm_fiber (r j n a : ℕ) (han : a < n) (P : List ℕ) (q t : ℕ) (S : List ℕ)
    (hP : P ∈ Perms a) (hS : S ∈ Perms (n - a)) :
    (((Perms n).filter (fun ρ => Valid ρ {a} ∧ BotExp r (std (ρ.drop a)) ∧
        BT r (nAbove (ρ.take a) ρ) (std (ρ.drop a)) ∧ j ≤ nTop (ρ.take a) ρ)).filter
      (fun ρ => cmF a ρ = (P, q, t, S))).card =
      if BotExp r S ∧ BT r q S ∧ j ≤ t then joinsQJ P ∅ S ∅ q t else 0 := by
  rw [cm_joinsQJ_eq hP hS, show a + (n - a) = n by omega, Finset.filter_filter]
  by_cases hc : BotExp r S ∧ BT r q S ∧ j ≤ t
  · rw [if_pos hc]
    congr 1
    apply Finset.filter_congr
    intro ρ _
    simp only [cmF, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, -, -, -⟩, e1, e2, e3, e4⟩
      exact ⟨e1, e4, h1, e2, e3⟩
    · rintro ⟨e1, e4, h1, e2, e3⟩
      refine ⟨⟨h1, ?_, ?_, ?_⟩, e1, e2, e3, e4⟩
      · rw [e4]; exact hc.1
      · rw [e2, e4]; exact hc.2.1
      · rw [e3]; exact hc.2.2
  · rw [if_neg hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ρ _ ⟨⟨-, h2, h3, h4⟩, he⟩
    simp only [cmF, Prod.mk.injEq] at he
    obtain ⟨-, e2, e3, e4⟩ := he
    apply hc
    rw [← e2, ← e3, ← e4]
    exact ⟨h2, h3, h4⟩

lemma cm_mid_sum (r j n a : ℕ) (ha : 1 ≤ a) (han : a < n) :
    ((Perms n).filter (fun τ => InC (eins τ a) ∧ BotExp (r + 1) (eins τ a) ∧
        Exposed j (eins τ a) ∅ ∧ BT (r + 1) j (eins τ a))).card =
      ∑ P ∈ Perms a, ∑ q ∈ Finset.range (n - a + 1), ∑ t ∈ Finset.range (n - a + 1),
        ∑ S ∈ Perms (n - a),
          if BotExp r S ∧ BT r q S ∧ j ≤ t then joinsQJ P ∅ S ∅ q t else 0 := by
  have e : (Perms n).filter (fun τ => InC (eins τ a) ∧ BotExp (r + 1) (eins τ a) ∧
        Exposed j (eins τ a) ∅ ∧ BT (r + 1) j (eins τ a)) =
      (Perms n).filter (fun ρ => Valid ρ {a} ∧ BotExp r (std (ρ.drop a)) ∧
        BT r (nAbove (ρ.take a) ρ) (std (ρ.drop a)) ∧ j ≤ nTop (ρ.take a) ρ) :=
    Finset.filter_congr (fun ρ hρ => cm_mid_iff hρ ha han)
  rw [e, Finset.card_eq_sum_card_fiberwise (f := cmF a)
    (t := Perms a ×ˢ Finset.range (n - a + 1) ×ˢ Finset.range (n - a + 1) ×ˢ Perms (n - a))]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun P hP => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    refine Finset.sum_congr rfl (fun S hS => ?_)
    exact cm_fiber r j n a han P q t S hP hS
  · intro ρ hρ
    rw [Finset.mem_coe, Finset.mem_filter] at hρ
    have hl := cf_len hρ.1
    rw [Finset.mem_coe]
    simp only [cmF, Finset.mem_product, Finset.mem_range]
    refine ⟨cm_std_take_perm hρ.1 (by omega), ?_, ?_, cm_std_drop_perm hρ.1 a⟩
    · have := cm_nAbove_le (ρ.take a) ρ
      rw [List.length_take_of_le (by omega)] at this
      omega
    · have := cm_nTop_le (ρ.take a) ρ
      rw [List.length_take_of_le (by omega)] at this
      omega

/-! ### Evaluating the fibre sum -/

lemma cm_inner_S {a b : ℕ} (r j : ℕ) {P : List ℕ} (hP : P ∈ Perms a) (ha : 0 < a) (hb : 0 < b)
    (q t : ℕ) :
    ∑ S ∈ Perms b, (if BotExp r S ∧ BT r q S ∧ j ≤ t then joinsQJ P ∅ S ∅ q t else 0) =
      (if InC P ∧ j ≤ t ∧ t ≤ q then Nat.multichoose (kslot P ∅ - 1) (q - t) else 0) *
        cfX r q b := by
  have h1 : ∀ S ∈ Perms b,
      (if BotExp r S ∧ BT r q S ∧ j ≤ t then joinsQJ P ∅ S ∅ q t else 0) =
      if InC S ∧ BotExp r S ∧ Exposed q S ∅ ∧ BT r q S then
        (if InC P ∧ j ≤ t ∧ t ≤ q then Nat.multichoose (kslot P ∅ - 1) (q - t) else 0)
      else 0 := by
    intro S hS
    rw [cm_joinsQJ_formula hP hS ha hb]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

lemma cm_hockey (k : ℕ) : ∀ m : ℕ,
    ∑ s ∈ Finset.range (m + 1), Nat.multichoose k s = Nat.multichoose (k + 1) m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, cm_hockey k m, Nat.multichoose_succ_succ, add_comm]

lemma cm_sum_t (k j q b : ℕ) (hq : q ≤ b) :
    ∑ t ∈ Finset.range (b + 1), (if j ≤ t ∧ t ≤ q then Nat.multichoose k (q - t) else 0) =
      if j ≤ q then Nat.multichoose (k + 1) (q - j) else 0 := by
  by_cases hjq : j ≤ q
  · rw [if_pos hjq, ← cm_hockey k (q - j), ← Finset.sum_filter]
    apply Finset.sum_nbij' (fun t => q - t) (fun s => q - s)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      show q - (q - t) = t
      omega
    · intro s hs
      simp only [Finset.mem_range] at hs
      show q - (q - s) = s
      omega
    · intro t _
      rfl
  · rw [if_neg hjq]
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg (by omega)]

lemma cm_reindex (j b n : ℕ) (hbn : b ≤ n) (f g : ℕ → ℕ) (hg : ∀ q, b < q → g q = 0) :
    ∑ q ∈ Finset.range (b + 1), (if j ≤ q then f (q - j) else 0) * g q =
      ∑ i ∈ Finset.range (n + 1), f i * g (j + i) := by
  have h1 : ∑ q ∈ Finset.range (b + 1), (if j ≤ q then f (q - j) else 0) * g q =
      ∑ q ∈ Finset.range (j + (n + 1)), (if j ≤ q then f (q - j) else 0) * g q := by
    apply Finset.sum_subset
    · intro q hq
      simp only [Finset.mem_range] at hq ⊢
      omega
    · intro q _ hq
      simp only [Finset.mem_range, not_lt] at hq
      rw [hg q (by omega), mul_zero]
  rw [h1, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · intro q hq
    simp only [Finset.mem_range] at hq
    rw [if_neg (by omega), zero_mul]

/-- the contribution of a fixed prefix `P` -/
lemma cm_prefix_sum (r j n a : ℕ) (ha : 1 ≤ a) (han : a < n) {P : List ℕ} (hP : P ∈ Perms a) :
    (∑ q ∈ Finset.range (n - a + 1), ∑ t ∈ Finset.range (n - a + 1), ∑ S ∈ Perms (n - a),
        if BotExp r S ∧ BT r q S ∧ j ≤ t then joinsQJ P ∅ S ∅ q t else 0) =
      if InC P then ∑ i ∈ Finset.range (n + 1),
        Nat.multichoose (kslot P ∅) i * cfX r (j + i) (n - a) else 0 := by
  have h2 : ∀ q ∈ Finset.range (n - a + 1), (∑ t ∈ Finset.range (n - a + 1),
      ∑ S ∈ Perms (n - a),
        if BotExp r S ∧ BT r q S ∧ j ≤ t then joinsQJ P ∅ S ∅ q t else 0) =
      if InC P then
        (if j ≤ q then Nat.multichoose (kslot P ∅) (q - j) else 0) * cfX r q (n - a)
      else 0 := by
    intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.sum_congr rfl (fun t _ => cm_inner_S r j hP (by omega) (by omega) q t),
      ← Finset.sum_mul]
    by_cases hC : InC P
    · have hk := cm_kslot_pos hP (by omega) hC
      have h3 : ∀ t ∈ Finset.range (n - a + 1),
          (if InC P ∧ j ≤ t ∧ t ≤ q then Nat.multichoose (kslot P ∅ - 1) (q - t) else 0) =
          (if j ≤ t ∧ t ≤ q then Nat.multichoose (kslot P ∅ - 1) (q - t) else 0) := by
        intro t _
        simp only [hC, true_and]
      rw [if_pos hC, Finset.sum_congr rfl h3, cm_sum_t _ j q (n - a) (by omega),
        show kslot P ∅ - 1 + 1 = kslot P ∅ by omega]
    · rw [if_neg hC, Finset.sum_eq_zero, zero_mul]
      intro t _
      rw [if_neg (fun h => hC h.1)]
  rw [Finset.sum_congr rfl h2]
  by_cases hC : InC P
  · simp only [if_pos hC]
    exact cm_reindex j (n - a) n (by omega) (fun i => Nat.multichoose (kslot P ∅) i)
      (fun q => cfX r q (n - a)) (fun q hq => cfX_zero r q (n - a) hq)
  · simp only [if_neg hC]
    exact Finset.sum_const_zero

lemma cm_case_mid (r j n a : ℕ) (ha : 1 ≤ a) (han : a < n) :
    ((Perms n).filter (fun τ => InC (eins τ a) ∧ BotExp (r + 1) (eins τ a) ∧
        Exposed j (eins τ a) ∅ ∧ BT (r + 1) j (eins τ a))).card =
      ∑ i ∈ Finset.range (n + 1), cmV a i * cfX r (j + i) (n - a) := by
  rw [cm_mid_sum r j n a ha han,
    Finset.sum_congr rfl (fun P hP => cm_prefix_sum r j n a ha han hP), ← Finset.sum_filter,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold cmV
  rw [if_neg (show ¬ a = 0 by omega), Finset.sum_mul]

/-! ### The growth identity -/

/-- (F4) growth identity: prepend a possibly empty block `P ∈ C` and a new minimum -/
theorem cmX_grow (r j n : ℕ) :
    cfX (r + 1) j (n + 1) =
      ∑ a ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        cmV a i * cfX r (j + i) (n - a) := by
  rw [cm_sum_pos]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_range] at ha
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [cm_case_zero, cm_rhs_zero]
  · rcases Nat.lt_or_ge a n with han | han
    · exact cm_case_mid r j n a ha0 han
    · have hna : a = n := by omega
      subst hna
      rw [cm_case_last r j a ha0, cm_rhs_last r j a ha0]

end A022558H3


-- ===== H3_coreF =====

/-!
`core_star` by the PDF route (Lemma 2, geometric law): growth identity for the two-index
family `cfX` (`cmX_grow`), reverse-complement symmetry, and an induction on the degree.
-/

namespace A022558H3

open A022558C Classical

/-- (core, PDF Lemma 2 consequence) `H_1 W_q = x H_q` in coefficient form -/
theorem core_star_F (q N : ℕ) (hq : 1 ≤ q) :
    ∑ i ∈ Finset.range (N + 1), Sf 0 1 i * Wq q (N + 1 - i) = Sf 0 q N :=
  core_star_of_grow cmV cmX_grow q N hq

end A022558H3


namespace A022558H3

theorem core_star (q N : ℕ) (hq : 1 ≤ q) :
    ∑ i ∈ Finset.range (N + 1), Sf 0 1 i * Wq q (N + 1 - i) = Sf 0 q N :=
  core_star_F q N hq

end A022558H3

-- ===== H3_econv =====

/-! `E_conv` from the core `core_star` and the bookkeeping decomposition of plain words by the
position of their minimum (PDF Section 3). -/

namespace A022558H3

open A022558C Classical PowerSeries

theorem ec_decomp (q n : ℕ) (hq : 1 ≤ q) :
    Sf 0 q (n + 1) = 2 * Sf 0 q n + Sf 1 q n + Wq q (n + 1) := ec_decomp' q n hq

lemma ec_top1 {n : ℕ} {σ : List ℕ} (hσ : σ ∈ Perms n) {i j : ℕ} (hi : i < σ.length)
    (hj : j < σ.length) (hij : i < j) (hti : σ.length ≤ σ[i] + 1) (htj : σ.length ≤ σ[j] + 1) :
    False := by
  have hnd : σ.Nodup := (mem_Perms.mp hσ).nodup_iff.mpr List.nodup_range
  have a := ec_perm_lt hσ i hi
  have b := ec_perm_lt hσ j hj
  have := (hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp (by omega)
  omega

theorem ec_Sf_zero_one (e b : ℕ) : Sf e 0 b = Sf e 1 b := by
  unfold Sf
  congr 1
  apply Finset.filter_congr
  intro x hx
  simp only [Suf, Finset.mem_filter, Finset.mem_product] at hx
  have hl := ec_perms_len hx.1.1
  constructor
  · rintro ⟨hb, -⟩
    refine ⟨hb, (ec_expo_iff hx.1.1 _).mpr ⟨by omega, fun i j hi hj hij hti htj => ?_, ?_⟩⟩
    · exact (ec_top1 hx.1.1 hi hj hij hti htj).elim
    · rintro ⟨i, e, j, c, hi, he, hj, hc, hie, hej, -, hti, htj, -⟩
      exact ec_top1 hx.1.1 hi hj (by omega) hti htj
  · rintro ⟨hb, -⟩
    exact ⟨hb, Nat.zero_le _⟩

theorem ec_Wq_one (m : ℕ) : Wq 1 m = if m = 1 then 1 else 0 := by
  unfold Wq
  rw [Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l hl ⟨-, -, i, j, k, hi, hj, hk, hij, hjk, -, hti, htk⟩
  exact ec_top1 hl hi hk (by omega) hti htk

theorem ec_Wq_zero (q : ℕ) (hq : 1 ≤ q) : Wq q 0 = 0 := by
  unfold Wq
  rw [if_neg (by omega)]
  simp only [add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l hl ⟨-, -, i, j, k, hi, hj, hk, hij, hjk, -⟩
  have := ec_perms_len hl
  omega

theorem ec_Sf_len0 (e q : ℕ) : Sf e q 0 = 0 := by
  unfold Sf
  simp

lemma ec_coeff_mul_mk (a b : ℕ → ℤ) (n : ℕ) :
    coeff n (mk a * mk b) = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk a) * coeff j (mk b))]
  simp

noncomputable def ecS (e q : ℕ) : PowerSeries ℤ := mk (fun b => (Sf e q b : ℤ))
noncomputable def ecW (q : ℕ) : PowerSeries ℤ := mk (fun b => (Wq q b : ℤ))

lemma ec_H_eq (q : ℕ) (hq : 1 ≤ q) :
    ecS 0 q = X * (2 * ecS 0 q + ecS 1 q) + ecW q := by
  ext n
  rcases n with _ | n
  · simp [ecS, ecW, ec_Sf_len0, ec_Wq_zero q hq]
  · rw [map_add, coeff_succ_X_mul]
    simp only [ecS, ecW, coeff_mk, map_add]
    rw [show (2 : PowerSeries ℤ) = C (2 : ℤ) by rfl, coeff_C_mul, coeff_mk, ec_decomp q n hq]
    push_cast; ring

lemma ec_W1 : ecW 1 = X := by
  ext n
  simp only [ecW, coeff_mk, ec_Wq_one, coeff_X]
  split_ifs <;> simp

lemma ec_star (q : ℕ) (hq : 1 ≤ q) : ecS 0 1 * ecW q = X * ecS 0 q := by
  ext n
  rcases n with _ | n
  · simp [ecS, ecW, ec_coeff_mul_mk, ec_Sf_len0]
  · rw [coeff_succ_X_mul]
    simp only [ecS, ecW]
    rw [ec_coeff_mul_mk, Finset.sum_range_succ, coeff_mk, ← core_star q n hq]
    simp [ec_Wq_zero q hq]

lemma ec_S_zero (e : ℕ) : ecS e 0 = ecS e 1 := by
  ext n; simp only [ecS, coeff_mk, ec_Sf_zero_one]

theorem E_conv' (q N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), Sf 0 0 i * Sf 1 q (N - i) =
      ∑ i ∈ Finset.range (N + 1), Sf 1 0 i * Sf 0 q (N - i) := by
  have key : ecS 0 0 * ecS 1 q = ecS 1 0 * ecS 0 q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact mul_comm _ _
    rw [ec_S_zero, ec_S_zero]
    have h1 := ec_H_eq 1 le_rfl
    have hqq := ec_H_eq q hq
    have s1 := ec_star q hq
    rw [ec_W1] at h1
    apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
    linear_combination (-ecS 0 1) * hqq + (ecS 0 q) * h1 - s1
  have := congrArg (coeff N) key
  simp only [ecS, ec_coeff_mul_mk] at this
  exact_mod_cast this

end A022558H3


-- ===== H3 =====

/-! Assembly: the sub-lemmas of `Work/H3Defs.lean` imply `H3`. -/

namespace A022558H3

open A022558C Classical PowerSeries

/-- convolution coefficient only depends on low coefficients -/
lemma coeff_mul_congr {f g h : PowerSeries ℤ} {n : ℕ}
    (hfg : ∀ i ≤ n, coeff i f = coeff i g) : coeff n (h * f) = coeff n (h * g) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [hfg p.2 (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega)]

lemma coeff_mul_mk (a b : ℕ → ℤ) (n : ℕ) :
    coeff n (mk a * mk b) = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk a) * coeff j (mk b))]
  simp

/-- the series of `G d w` -/
noncomputable def gser (d w : ℕ) : PowerSeries ℤ := mk (fun M => (G d w M : ℤ))

noncomputable def sser (e q : ℕ) : PowerSeries ℤ := mk (fun b => (Sf e q b : ℤ))

lemma expo_le (σ : List ℕ) (E : Finset ℕ) : expo σ E ≤ σ.length := Nat.findGreatest_le _

lemma Sf_zero (e q : ℕ) : Sf e q 0 = 0 := by
  unfold Sf
  simp

lemma mem_Suf {e b : ℕ} {S : List ℕ × Finset ℕ} (h : S ∈ Suf e b) :
    S.1 ∈ Perms b ∧ S.2 ∈ Cuts b e ∧ Valid S.1 S.2 := by
  unfold Suf at h
  rw [Finset.mem_filter, Finset.mem_product] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma mem_Pre {d w a : ℕ} {P : List ℕ × Finset ℕ} (h : P ∈ Pre d w a) :
    P.1 ∈ Perms a ∧ P.2 ∈ Cuts a d ∧ Valid P.1 P.2 := by
  unfold Pre at h
  rw [Finset.mem_filter, Finset.mem_product] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

lemma perms_length {n : ℕ} {l : List ℕ} (h : l ∈ Perms n) : l.length = n :=
  (mem_Perms.mp h).length_eq.trans List.length_range

lemma cuts_sub {a d : ℕ} {D : Finset ℕ} (h : D ∈ Cuts a d) : D ⊆ Finset.Ioo 0 a :=
  (Finset.mem_powersetCard.mp h).1

/-- coefficient of the prefix part -/
noncomputable def Acoef (d w q a : ℕ) : ℤ :=
  if a = 0 then 0 else ∑ P ∈ Pre d w a, (((kslot P.1 P.2 + q - 1).choose q : ℕ) : ℤ)

/-- the sum over suffixes of the joins, for a fixed prefix -/
lemma sum_joins (d w a e b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hbN : b ≤ N)
    (P : List ℕ × Finset ℕ) (hP : P ∈ Pre d w a) :
    (∑ S ∈ Suf e b, (joins P.1 P.2 S.1 S.2 : ℤ)) =
      ∑ q ∈ Finset.range (N + 1), (((kslot P.1 P.2 + q - 1).choose q : ℕ) : ℤ) * Sf e q b := by
  obtain ⟨hP1, hP2, hP3⟩ := mem_Pre hP
  have hPl := perms_length hP1
  have step : ∀ S ∈ Suf e b, (joins P.1 P.2 S.1 S.2 : ℤ) =
      ∑ q ∈ Finset.range (N + 1),
        if q ≤ expo S.1 S.2 then (((kslot P.1 P.2 + q - 1).choose q : ℕ) : ℤ) else 0 := by
    intro S hS
    obtain ⟨hS1, hS2, hS3⟩ := mem_Suf hS
    have hSl := perms_length hS1
    rw [joins_card' P.1 P.2 S.1 S.2 (by rw [hPl]; exact hP1) (by rw [hPl]; exact cuts_sub hP2) hP3
      (by omega) (by rw [hSl]; exact hS1) (by rw [hSl]; exact cuts_sub hS2) hS3 (by omega)]
    have hle : expo S.1 S.2 + 1 ≤ N + 1 := by
      have := expo_le S.1 S.2; omega
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    rw [Finset.sum_eq_zero (s := Finset.Ico _ _) (fun q hq => by
      rw [Finset.mem_Ico] at hq; rw [if_neg (by omega)]), add_zero]
    push_cast
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [Finset.mem_range] at hq
    rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  unfold Sf
  congr 1
  exact Finset.filter_congr (fun S _ => by simp only [hb, true_and])

lemma G_series (d w e N M : ℕ) (hM : M ≤ N) :
    (G (d + 1 + e) w M : ℤ) =
      coeff M (∑ q ∈ Finset.range (N + 1), mk (Acoef d w q) * sser e q) := by
  rw [map_sum, G_split_proof]
  have hR : ∀ q ∈ Finset.range (N + 1), coeff M (mk (Acoef d w q) * sser e q) =
      ∑ a ∈ Finset.Ioo 0 M, Acoef d w q a * Sf e q (M - a) := by
    intro q _
    unfold sser
    rw [coeff_mul_mk]
    symm
    refine Finset.sum_subset (fun a ha => by
      rw [Finset.mem_Ioo] at ha; rw [Finset.mem_range]; omega) (fun a ha hna => ?_)
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ioo] at hna
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0; simp [Acoef]
    · have : a = M := by omega
      subst this; simp [Sf_zero]
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_Ioo] at ha
  rw [Finset.sum_congr rfl (fun P hP => sum_joins d w a e (M - a) N (by omega) (by omega)
    (by omega) P hP), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← Finset.sum_mul]
  unfold Acoef
  rw [if_neg (by omega)]

lemma E_series (q : ℕ) : sser 0 0 * sser 1 q = sser 1 0 * sser 0 q := by
  ext n
  unfold sser
  rw [coeff_mul_mk, coeff_mul_mk]
  exact_mod_cast E_conv' q n

/-- Theorem 3 of the PDF, as a series identity: `(B - 1) G_{d+1} = E_0 G_d`. -/
theorem thm3 (d w : ℕ) (hd : 1 ≤ d) : sser 0 0 * gser (d + 1) w = sser 1 0 * gser d w := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  ext N
  have h1 : ∀ i ≤ N, coeff i (gser (d' + 1 + 1) w) =
      coeff i (∑ q ∈ Finset.range (N + 1), mk (Acoef d' w q) * sser 1 q) := by
    intro i hi
    unfold gser
    rw [coeff_mk]
    exact G_series d' w 1 N i hi
  have h0 : ∀ i ≤ N, coeff i (gser (d' + 1) w) =
      coeff i (∑ q ∈ Finset.range (N + 1), mk (Acoef d' w q) * sser 0 q) := by
    intro i hi
    unfold gser
    rw [coeff_mk]
    have := G_series d' w 0 N i hi
    rw [Nat.add_zero] at this
    exact this
  rw [coeff_mul_congr h1, coeff_mul_congr h0, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun q _ => by rw [mul_left_comm, E_series, mul_left_comm])]

/-- `C(L,d) - C(L0,d)` combinations of the `gser d w` -/
noncomputable def Ws (L L0 w J : ℕ) : PowerSeries ℤ :=
  ∑ d ∈ Finset.range J, ((L.choose d : ℤ) - (L0.choose d : ℤ)) • gser d w

lemma key_series (l w J : ℕ) :
    sser 0 0 * Ws (l + 1) 1 w (J + 1) = sser 0 0 * Ws l 0 w (J + 1) + sser 1 0 * Ws l 0 w J := by
  unfold Ws
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun d => ((l.choose d : ℤ) - _) • _)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.cast_add, sub_self, zero_smul,
    add_zero]
  have hsplit : ∀ d ∈ Finset.range J,
      (((l.choose d : ℤ) + (l.choose (d + 1) : ℤ)) - ((Nat.choose 0 d : ℤ) + (Nat.choose 0 (d + 1) : ℤ))) •
        (sser 0 0 * gser (d + 1) w) =
      ((l.choose (d + 1) : ℤ) - (Nat.choose 0 (d + 1) : ℤ)) • (sser 0 0 * gser (d + 1) w) +
      ((l.choose d : ℤ) - (Nat.choose 0 d : ℤ)) • (sser 1 0 * gser d w) := by
    intro d _
    rcases d with _ | d
    · simp
    · rw [thm3 (d + 1) w (by omega), ← add_smul]
      congr 1
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

lemma Cuts_empty {M d : ℕ} (h : M ≤ d) (hd : 1 ≤ d) : Cuts M d = ∅ := by
  unfold Cuts
  rw [Finset.powersetCard_eq_empty, Nat.card_Ioo]
  omega

lemma G_zero {d w M : ℕ} (h : M ≤ d) (hd : 1 ≤ d) : G d w M = 0 := by
  unfold G
  rw [Cuts_empty h hd]
  simp

lemma mwAux_empty (sh : ℕ) (l : List ℕ) (i c : ℕ) :
    mwAux ∅ sh l i c = l.map (· + sh) ++ [c] := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => simp [mwAux, ih]

lemma valid_empty (σ : List ℕ) : Valid σ ∅ ↔ InC σ := by
  unfold Valid mword
  rw [mwAux_empty, Finset.card_empty, inC_append_iff (by simp), inC_map (fun a b h => by simp; omega)]

lemma Sf00 (i : ℕ) (hi : 1 ≤ i) : Sf 0 0 i = bC i := by
  unfold Sf Suf bC Cuts
  rw [Finset.powersetCard_zero]
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hx
    rw [h2] at h3
    exact ⟨h1, (valid_empty _).mp h3⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx hy
    exact Prod.ext hxy (hx.1.1.2.trans hy.1.1.2.symm)
  · intro σ hσ
    simp only [Finset.mem_filter] at hσ
    refine ⟨(σ, ∅), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨⟨⟨hσ.1, trivial⟩, (valid_empty _).mpr hσ.2⟩, by omega, Nat.zero_le _⟩

lemma Sf_zero' (e q : ℕ) : Sf e q 0 = 0 := Sf_zero e q

lemma coeff_Ws (L L0 w J M : ℕ) :
    coeff M (Ws L L0 w J) = ∑ d ∈ Finset.range J, ((L.choose d : ℤ) - (L0.choose d : ℤ)) * G d w M := by
  unfold Ws gser
  rw [map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_zsmul, coeff_mk, smul_eq_mul]

lemma coeff_Ws_zero (L L0 w J : ℕ) : coeff 0 (Ws L L0 w J) = 0 := by
  rw [coeff_Ws]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  rcases d with _ | d
  · simp
  · rw [G_zero (by omega) (by omega)]; simp

lemma coeff_Ws_trunc (L L0 w J M : ℕ) (hM : 1 ≤ M) (hJ : M ≤ J) :
    coeff M (Ws L L0 w J) = ∑ d ∈ Finset.range M, ((L.choose d : ℤ) - (L0.choose d : ℤ)) * G d w M := by
  rw [coeff_Ws]
  symm
  refine Finset.sum_subset (fun d hd => by
    rw [Finset.mem_range] at hd ⊢; omega) (fun d hd hnd => ?_)
  rw [Finset.mem_range] at hnd
  rw [G_zero (by omega) (by omega)]; simp

lemma reindex (F : ℕ → ℤ) (m : ℕ) (h0 : F 0 = 0) (h1 : F (m + 1) = 0) :
    ∑ k ∈ Finset.range (m + 2), F k = ∑ j ∈ Finset.range m, F (j + 1) := by
  rw [Finset.sum_range_succ, h1, add_zero, Finset.sum_range_succ', h0, add_zero]

end A022558H3

namespace A022558H3

open A022558C Classical PowerSeries

lemma coeff_conv (a : ℕ → ℤ) (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (mk a * f) = ∑ k ∈ Finset.range (n + 1), a k * coeff (n - k) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk a) * coeff j f)]
  simp

lemma ofFn_P1 : List.ofFn ![2, 1, 4, 3] = P1 := rfl
lemma ofFn_P2 : List.ofFn ![4, 1, 5, 2, 6, 3] = P2 := rfl

lemma h_bC (n : ℕ) : Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          0 ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < 0 → p i < p j} = bC n := by
  unfold bC
  rw [← card_eq (fun l => InC l)]
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun p => ?_))
  rw [avoids_iff, avoids_iff, ofFn_P1, ofFn_P2]
  unfold InC
  constructor
  · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨a, b, Nat.zero_le _, fun i j _ hj => absurd hj (Nat.not_lt_zero _)⟩

lemma Ws_trunc (L L0 w J : ℕ) :
    ∀ i ≤ J, coeff i (Ws L L0 w (J + 1)) = coeff i (Ws L L0 w J) := by
  intro i hi
  rw [coeff_Ws, coeff_Ws, Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0; simp
  · rw [G_zero hi hpos]; simp

end A022558H3

namespace A022558H3

open A022558C Classical PowerSeries

theorem H3_holds : OMA.R_oeis_a022558_R1_H2_R1.H3 := by
  intro h u hh hu l m w
  have hb : ∀ n, h n 0 = (bC n : ℤ) := fun n => by rw [hh n 0, h_bC]
  have hu' : ∀ L M, 1 ≤ M → u L M w = ∑ d ∈ Finset.range M, (L.choose d : ℤ) * G d w M := by
    intro L M hM
    rw [hu, u_decomp' L M w hM]
    push_cast
    rfl
  have key := congrArg (coeff (m + 1)) (key_series l w (m + 2))
  rw [map_add, coeff_mul_congr (fun i hi => (Ws_trunc l 0 w (m + 2) i (by omega)).symm)] at key
  have hs : ∀ e q, sser e q = mk (fun b => (Sf e q b : ℤ)) := fun _ _ => rfl
  rw [hs, hs, coeff_conv, coeff_conv, coeff_conv] at key
  rw [reindex _ m (by simp [Sf_zero]) (by simp [coeff_Ws_zero]),
    reindex _ m (by simp [Sf_zero]) (by simp [coeff_Ws_zero]),
    reindex _ m (by simp [Sf_zero]) (by simp [coeff_Ws_zero]), ← Finset.sum_add_distrib] at key
  have hL : ∀ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
      (Sf 0 0 (j + 1) : ℤ) * coeff (m + 1 - (j + 1)) (Ws (l + 1) 1 w (m + 2 + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hb, Sf00 _ (by omega), show m + 1 - (j + 1) = m - j by omega,
      coeff_Ws_trunc _ _ _ _ _ (by omega) (by omega), hu' _ _ (by omega), hu' _ _ (by omega),
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  have hR : ∀ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w) =
      (Sf 0 0 (j + 1) : ℤ) * coeff (m + 1 - (j + 1)) (Ws l 0 w (m + 2 + 1)) +
      (Sf 1 0 (j + 1) : ℤ) * coeff (m + 1 - (j + 1)) (Ws l 0 w (m + 2 + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hi := imin_count_proof (j + 1) (by omega)
    have hi' : (Sf 1 0 (j + 1) : ℤ) = bC (j + 2) - 2 * bC (j + 1) := by
      rw [← hi]; push_cast; ring
    rw [hb, hb, Sf00 _ (by omega), hi', show m + 1 - (j + 1) = m - j by omega,
      coeff_Ws_trunc _ _ _ _ _ (by omega) (by omega), hu' _ _ (by omega), hu' _ _ (by omega),
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact key

end A022558H3

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H3 := A022558H3.H3_holds

