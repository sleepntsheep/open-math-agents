import OMAReductions.R_oeis_a022558_R1_H2_R1
import Mathlib

/-!
Shared definitions for the proof of `OMA.R_oeis_a022558_R1_H2_R1.H4`.

`S = ℚ[t][[x]]`.  The exact-run generating function `F = Σ e(n,r) x^n t^r` of a solution
satisfies the fixed point equation `F = RHS F` (functional equation (1) of the informal proof):
`F = 1 + xF + x(t-1)/(1-xt) + x (F-1) G + x D Φ` where
* `G = (tF - B)/(t-1)` (cumulative runs, `Gs`),
* `B = F(x,1)` (`ev1`), `R = c/b` with `b = (B-1)/x`, `c = (B-1-x)/x^2 - (B-1)/x` (`Rfun`),
* `D = (F-1)/x - (1+t)F + 1` (`Dfun`),
* `Φ = Σ_k x^k Σ_l e(k,l) P_l(t,R)` with `P_l = Σ_{j≤l} t^j Σ_{a<l-j} R^a` (`Phi`).
-/

namespace A022558H4

abbrev P := Polynomial ℚ
abbrev S := PowerSeries (Polynomial ℚ)
abbrev Q := PowerSeries ℚ

/-- the variable `t` in `S` -/
noncomputable def tS : S := PowerSeries.C Polynomial.X

noncomputable def liftC : Q →+* S := PowerSeries.map Polynomial.C

/-- evaluation at `t = 1` -/
noncomputable def ev1 : S →+* Q := PowerSeries.map (Polynomial.evalRingHom 1)

/-- `Σ_k x^k Y_k` -/
noncomputable def xsum (Y : ℕ → S) : S :=
  PowerSeries.mk fun N => ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff (N - k) (Y k)

noncomputable def gm (l : ℕ) : P := ∑ j ∈ Finset.range (l + 1), Polynomial.X ^ j

/-- exact run polynomial to cumulative run polynomial: `t^l ↦ 1 + t + ... + t^l` -/
noncomputable def geomtr (p : P) : P := p.sum fun l a => Polynomial.C a * gm l

noncomputable def Sg (R : S) (i : ℕ) : S := ∑ a ∈ Finset.range i, R ^ a

/-- `P_l(t,R) = Σ_{j ≤ l} t^j Σ_{a < l-j} R^a` -/
noncomputable def Pl (R : S) : ℕ → S
  | 0 => 0
  | l + 1 => Sg R (l + 1) + tS * Pl R l

noncomputable def Ptr (R : S) (p : P) : S :=
  p.sum fun l a => PowerSeries.C (Polynomial.C a) * Pl R l

noncomputable def Gs (F : S) : S := PowerSeries.mk fun k => geomtr (PowerSeries.coeff k F)

noncomputable def Phi (R F : S) : S := xsum fun k => Ptr R (PowerSeries.coeff k F)

noncomputable def Dfun (F : S) : S :=
  PowerSeries.mk fun m => PowerSeries.coeff (m + 1) F - (1 + Polynomial.X) * PowerSeries.coeff m F +
    (if m = 0 then 1 else 0)

/-- `x (t - 1) / (1 - x t)` -/
noncomputable def E1 : S :=
  PowerSeries.mk fun n => if n = 0 then 0 else Polynomial.X ^ n - Polynomial.X ^ (n - 1)

noncomputable def bOf (B : Q) : Q := PowerSeries.mk fun j => PowerSeries.coeff (j + 1) B

noncomputable def cOf (B : Q) : Q :=
  PowerSeries.mk fun j => PowerSeries.coeff (j + 2) B - PowerSeries.coeff (j + 1) B

noncomputable def Rfun (B : Q) : S := liftC (cOf B * (bOf B)⁻¹)

noncomputable def RHS (F : S) : S :=
  1 + PowerSeries.X * F + E1 +
    PowerSeries.X * (Gs F * (F - 1) + Phi (Rfun (ev1 F)) F * Dfun F)

/-- the exact-run generating function of an array `h` (cumulative counts) -/
noncomputable def Fh (h : ℕ → ℕ → ℤ) : S :=
  PowerSeries.mk fun n => ∑ r ∈ Finset.range (n + 1),
    Polynomial.C (((h n r - h n (r + 1) : ℤ) : ℚ)) * Polynomial.X ^ r


end A022558H4


namespace A022558H4

open PowerSeries

noncomputable def ee (h : ℕ → ℕ → ℤ) (k l : ℕ) : ℚ := (h k l : ℚ) - h k (l + 1)

theorem tr_geom_succ {α : Type*} [CommRing α] (R : α) (l : ℕ) :
    ∑ a ∈ Finset.range (l + 1), R ^ a = 1 + R * ∑ a ∈ Finset.range l, R ^ a := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => pow_succ' R a

theorem tr_coeff_Fh_poly (h : ℕ → ℕ → ℤ) (n r : ℕ) :
    (coeff n (Fh h)).coeff r = if r < n + 1 then ee h n r else 0 := by
  simp only [Fh, coeff_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  simp [ee, Finset.mem_range]

theorem tr_ee_zero (h : ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0) {n r : ℕ} (hr : n < r) :
    ee h n r = 0 := by
  simp [ee, hz n r hr, hz n (r + 1) (by omega)]

theorem tr_cF (h : ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0) (n r : ℕ) :
    (coeff n (Fh h)).coeff r = ee h n r := by
  rw [tr_coeff_Fh_poly]
  split_ifs with H
  · rfl
  · exact (tr_ee_zero h hz (by omega)).symm

theorem tr_natDeg (h : ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0) (n : ℕ) :
    (coeff n (Fh h)).natDegree < n + 1 := by
  rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [tr_cF h hz]
  exact tr_ee_zero h hz hN

theorem tr_sum_Fh {M : Type*} [AddCommMonoid M] (h : ℕ → ℕ → ℤ)
    (hz : ∀ n w : ℕ, n < w → h n w = 0) (n : ℕ) (f : ℕ → ℚ → M) (hf : ∀ l, f l 0 = 0) :
    (coeff n (Fh h)).sum f = ∑ l ∈ Finset.range (n + 1), f l (ee h n l) := by
  rw [Polynomial.sum_over_range' _ hf _ (tr_natDeg h hz n)]
  exact Finset.sum_congr rfl fun l _ => by rw [tr_cF h hz]

theorem tr_coeff_Gs (h : ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0) (k : ℕ) :
    coeff k (Gs (Fh h)) = ∑ l ∈ Finset.range (k + 1), Polynomial.C (ee h k l) * gm l := by
  rw [Gs, coeff_mk, geomtr, tr_sum_Fh h hz k _ (fun l => by simp)]

theorem tr_Ptr (h : ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0) (R : S) (k : ℕ) :
    Ptr R (coeff k (Fh h)) =
      ∑ l ∈ Finset.range (k + 1), PowerSeries.C (Polynomial.C (ee h k l)) * Pl R l := by
  rw [Ptr, tr_sum_Fh h hz k _ (fun l => by simp)]

theorem tr_ev1 (h : ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0) (n : ℕ) :
    coeff n (ev1 (Fh h)) = (h n 0 : ℚ) := by
  rw [ev1, coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum,
    tr_sum_Fh h hz n _ (fun l => by simp)]
  simp only [one_pow, mul_one, ee]
  rw [Finset.sum_range_sub' (fun l => (h n l : ℚ)), hz n (n + 1) (by omega)]
  simp

theorem tr_coeff_mul_congr (A A' B : S) (n : ℕ) (hA : ∀ i ≤ n, coeff i A = coeff i A') :
    coeff n (A * B) = coeff n (A' * B) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hA p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]

theorem tr_coeff_xsum_mul (Y : ℕ → S) (B : S) (n : ℕ) :
    coeff n (xsum Y * B) = ∑ k ∈ Finset.range (n + 1), coeff (n - k) (Y k * B) := by
  rw [tr_coeff_mul_congr (xsum Y) (∑ k ∈ Finset.range (n + 1), X ^ k * Y k) B n]
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_assoc, coeff_X_pow_mul', if_pos (by simp at hk; omega)]
  · intro i hi
    rw [xsum, coeff_mk, map_sum]
    simp only [coeff_X_pow_mul']
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp
    omega

noncomputable def Wq (u : ℕ → ℕ → ℕ → ℤ) (w l : ℕ) : Q := PowerSeries.mk fun q => (u l (q + 1) w : ℚ)

theorem tr_lin_W (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ) (B : Q)
    (hB : ∀ n, coeff n B = (h n 0 : ℚ))
    (hlin : ∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w))
    (w l : ℕ) :
    bOf B * (Wq u w (l + 1) - Wq u w 1) = cOf B * (Wq u w l - Wq u w 0) := by
  ext i
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have H := congrArg (fun z : ℤ => (z : ℚ)) (hlin l (i + 1) w)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub] at H
  simp only [bOf, cOf, Wq, coeff_mk, map_sub, hB]
  convert H using 1 <;> refine Finset.sum_congr rfl fun j hj => ?_ <;>
    rw [show i + 1 - j = i - j + 1 by simp at hj; omega]


theorem tr_law_W (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ) (B : Q)
    (hB : ∀ n, coeff n B = (h n 0 : ℚ))
    (hlin : ∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w))
    (hb : (bOf B)⁻¹ * bOf B = 1) (w l : ℕ) :
    Wq u w l - Wq u w 0 =
      (∑ a ∈ Finset.range l, (cOf B * (bOf B)⁻¹) ^ a) * (Wq u w 1 - Wq u w 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have H := tr_lin_W h u B hB hlin w l
    have H2 : Wq u w (l + 1) - Wq u w 1 = cOf B * (bOf B)⁻¹ * (Wq u w l - Wq u w 0) := by
      calc _ = (bOf B)⁻¹ * bOf B * (Wq u w (l + 1) - Wq u w 1) := by rw [hb, one_mul]
        _ = _ := by rw [mul_assoc, H]; ring
    rw [tr_geom_succ]
    linear_combination H2 + (cOf B * (bOf B)⁻¹) * ih

theorem tr_coeff_liftC_mul (A : Q) (Y : S) (i s : ℕ) :
    (coeff i (liftC A * Y)).coeff s = coeff i (A * PowerSeries.mk fun b => (coeff b Y).coeff s) := by
  rw [coeff_mul, coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [liftC, coeff_map, Polynomial.coeff_C_mul]

theorem tr_h1 (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j)) (w : ℕ) :
    h 1 w = if w = 1 then 1 else h 0 w := by
  simpa using hrec 0 w

theorem tr_dfun_zero (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j)) :
    coeff 0 (Dfun (Fh h)) = 0 := by
  have h1 := tr_h1 h u hrec
  ext r
  simp only [Dfun, coeff_mk, Polynomial.coeff_add, Polynomial.coeff_sub, add_mul,
    one_mul, tr_cF h hz, Polynomial.coeff_zero]
  rcases r with _ | _ | r
  · simp [ee, h1, h00, hz 0 1]
  · rw [Polynomial.coeff_X_mul, tr_cF h hz]
    simp [ee, h1, hz, h00, Polynomial.coeff_one]
  · rw [Polynomial.coeff_X_mul, tr_cF h hz]
    simp [ee, h1, hz, Polynomial.coeff_one]

theorem tr_dfun_succ (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hu : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (b s : ℕ) :
    (coeff (b + 1) (Dfun (Fh h))).coeff s =
      ((u 1 (b + 1) s : ℚ) - u 1 (b + 1) (s + 1)) - ((u 0 (b + 1) s : ℚ) - u 0 (b + 1) (s + 1)) := by
  obtain ⟨h0a, h1a⟩ := hu (b + 1) s (by omega)
  obtain ⟨h0b, h1b⟩ := hu (b + 1) (s + 1) (by omega)
  rw [h0a, h0b, h1a, h1b]
  simp only [Dfun, coeff_mk, if_neg (Nat.succ_ne_zero b), add_zero, Polynomial.coeff_sub, add_mul,
    one_mul, Polynomial.coeff_add, tr_cF h hz]
  cases s with
  | zero => simp [ee]
  | succ s => rw [Polynomial.coeff_X_mul, tr_cF h hz]; simp [ee]; ring


theorem tr_hb (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j)) :
    (bOf (ev1 (Fh h)))⁻¹ * bOf (ev1 (Fh h)) = 1 := by
  apply PowerSeries.inv_mul_cancel
  rw [← coeff_zero_eq_constantCoeff_apply, bOf, coeff_mk, tr_ev1 h hz, tr_h1 h u hrec]
  simp [h00]

theorem tr_Vlaw (A : Q) (W : ℕ → ℕ → Q) (s L : ℕ)
    (hlaw : ∀ w, W w L - W w 0 = A * (W w 1 - W w 0)) :
    W s L - W (s + 1) L = (W s 0 - W (s + 1) 0) + A * ((W s 1 - W (s + 1) 1) - (W s 0 - W (s + 1) 0)) := by
  linear_combination hlaw s - hlaw (s + 1)

theorem tr_hD (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j)) :
    Dfun (Fh h) = X * PowerSeries.mk (fun m => coeff (m + 1) (Dfun (Fh h))) := by
  ext m
  cases m with
  | zero => rw [coeff_zero_X_mul, tr_dfun_zero h u h00 hz hrec]
  | succ m => rw [coeff_succ_X_mul, coeff_mk]

theorem tr_hW (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hu : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1)) (s : ℕ) :
    (PowerSeries.mk fun b => (coeff b (PowerSeries.mk (fun m => coeff (m + 1) (Dfun (Fh h))))).coeff s) =
      ((Wq u s 1 - Wq u (s + 1) 1) - (Wq u s 0 - Wq u (s + 1) 0)) := by
  ext b
  rw [coeff_mk, coeff_mk, tr_dfun_succ h u hz hu]
  simp only [map_sub, Wq, coeff_mk]


theorem tr_SgD (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j))
    (hu : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (A : Q) (i s : ℕ) :
    (coeff (i + 1) (liftC A * Dfun (Fh h))).coeff s =
      coeff i (A * ((Wq u s 1 - Wq u (s + 1) 1) - (Wq u s 0 - Wq u (s + 1) 0))) := by
  rw [tr_hD h u h00 hz hrec, mul_left_comm, coeff_succ_X_mul, tr_coeff_liftC_mul, tr_hW h u hz hu s]

theorem tr_K (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j))
    (hu : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (hlin : ∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w)) (L i s : ℕ) :
    ((u L (i + 1) s : ℚ) - u L (i + 1) (s + 1)) =
      ee h (i + 1) s + (coeff (i + 1) (Sg (Rfun (ev1 (Fh h))) L * Dfun (Fh h))).coeff s := by
  have hB : ∀ n, coeff n (ev1 (Fh h)) = (h n 0 : ℚ) := tr_ev1 h hz
  have hb := tr_hb h u h00 hz hrec
  have e1 := congrArg (coeff i) (tr_Vlaw _ (Wq u) s L
    (fun w => tr_law_W h u (ev1 (Fh h)) hB hlin hb w L))
  have eL : coeff i (Wq u s L - Wq u (s + 1) L) = (u L (i + 1) s : ℚ) - u L (i + 1) (s + 1) := by
    simp only [map_sub, Wq, coeff_mk]
  have e0 : coeff i (Wq u s 0 - Wq u (s + 1) 0) = ee h (i + 1) s := by
    simp only [map_sub, Wq, coeff_mk, ee, (hu (i + 1) s (by omega)).1, (hu (i + 1) (s + 1) (by omega)).1]
  have hSg : Sg (Rfun (ev1 (Fh h))) L =
      liftC (∑ a ∈ Finset.range L, (cOf (ev1 (Fh h)) * (bOf (ev1 (Fh h)))⁻¹) ^ a) := by
    simp only [Sg, Rfun, map_sum, map_pow]
  rw [← eL, e1, map_add, e0, hSg, tr_SgD h u h00 hz hrec hu]

theorem tr_Q (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j))
    (hu : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (hlin : ∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w)) (i l r : ℕ) :
    ∑ j ∈ Finset.range (l + 1), ((u (l - j) (i + 1) (r - j) : ℚ) - u (l - j) (i + 1) (r + 1 - j)) =
      (gm l * coeff (i + 1) (Fh h) +
        coeff (i + 1) (Pl (Rfun (ev1 (Fh h))) l * Dfun (Fh h))).coeff r := by
  induction l generalizing r with
  | zero =>
    simp [gm, Pl, (hu (i + 1) r (by omega)).1, (hu (i + 1) (r + 1) (by omega)).1, tr_cF h hz, ee]
  | succ l ih =>
    rw [Finset.sum_range_succ']
    have hgm : gm (l + 1) = 1 + Polynomial.X * gm l := tr_geom_succ _ _
    have hpoly : gm (l + 1) * coeff (i + 1) (Fh h) +
        coeff (i + 1) (Pl (Rfun (ev1 (Fh h))) (l + 1) * Dfun (Fh h)) =
        (coeff (i + 1) (Fh h) + coeff (i + 1) (Sg (Rfun (ev1 (Fh h))) (l + 1) * Dfun (Fh h))) +
          Polynomial.X * (gm l * coeff (i + 1) (Fh h) +
            coeff (i + 1) (Pl (Rfun (ev1 (Fh h))) l * Dfun (Fh h))) := by
      rw [hgm, Pl, add_mul, add_mul, map_add, mul_assoc tS, tS, coeff_C_mul]
      ring
    rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_add, tr_cF h hz]
    rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, tr_K h u h00 hz hrec hu hlin]
    cases r with
    | zero =>
      simp
    | succ r =>
      rw [Polynomial.coeff_X_mul, ← ih r]
      have : ∀ j ∈ Finset.range (l + 1),
          ((u (l + 1 - (j + 1)) (i + 1) (r + 1 - (j + 1)) : ℚ) -
            u (l + 1 - (j + 1)) (i + 1) (r + 1 + 1 - (j + 1))) =
          ((u (l - j) (i + 1) (r - j) : ℚ) - u (l - j) (i + 1) (r + 1 - j)) := by
        intro j _
        simp only [Nat.add_sub_add_right]
      rw [Finset.sum_congr rfl this]
      ring

theorem tr_hsum (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j))
    (hF0 : coeff 0 (Fh h) = 1) (R : S) (n : ℕ) :
    coeff n (Gs (Fh h) * (Fh h - 1)) + coeff n (Phi R (Fh h) * Dfun (Fh h)) =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), Polynomial.C (ee h k l) *
        (gm l * coeff (n - k) (Fh h) + coeff (n - k) (Pl R l * Dfun (Fh h))) := by
  have hD0 : ∀ A : S, coeff 0 (A * Dfun (Fh h)) = 0 := fun A => by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply (Dfun (Fh h)),
      tr_dfun_zero h u h00 hz hrec, mul_zero]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Phi, tr_coeff_xsum_mul,
    Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.sub_self, hD0, map_sub, hF0, coeff_one, if_true, sub_self, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : n - k ≠ 0 := by simp at hk; omega
  rw [tr_coeff_Gs h hz, tr_Ptr h hz, if_neg hk', sub_zero, Finset.sum_mul,
    Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc (PowerSeries.C _), coeff_C_mul]
  ring

theorem translation' (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ)
    (h00 : h 0 0 = 1) (hz : ∀ n w : ℕ, n < w → h n w = 0)
    (hrec : ∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j))
    (hu : ∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))
    (hlin : ∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w)) :
    PowerSeries.coeff 0 (Fh h) = 1 ∧ Fh h = RHS (Fh h) ∧
      ∀ n : ℕ, PowerSeries.coeff n (ev1 (Fh h)) = (h n 0 : ℚ) := by
  have hF0 : coeff 0 (Fh h) = 1 := by
    ext r
    rw [tr_cF h hz, Polynomial.coeff_one]
    cases r <;> simp [ee, h00, hz]
  refine ⟨hF0, ?_, tr_ev1 h hz⟩
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [hF0]
    simp [RHS, E1]
  | succ n =>
    refine Polynomial.ext fun r => ?_
    have hQ : ∀ k ∈ Finset.range n, ∀ l, (gm l * coeff (n - k) (Fh h) +
        coeff (n - k) (Pl (Rfun (ev1 (Fh h))) l * Dfun (Fh h))).coeff r =
        ∑ j ∈ Finset.range (l + 1), ((u (l - j) (n - k) (r - j) : ℚ) - u (l - j) (n - k) (r + 1 - j)) := by
      intro k hk l
      obtain ⟨i, hi⟩ : ∃ i, n - k = i + 1 := ⟨n - k - 1, by simp at hk; omega⟩
      rw [hi]
      exact (tr_Q h u h00 hz hrec hu hlin i l r).symm
    have hR : coeff (n + 1) (RHS (Fh h)) = coeff n (Fh h) + (Polynomial.X ^ (n + 1) - Polynomial.X ^ n) +
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), Polynomial.C (ee h k l) *
          (gm l * coeff (n - k) (Fh h) + coeff (n - k) (Pl (Rfun (ev1 (Fh h))) l * Dfun (Fh h))) := by
      rw [RHS, map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_add,
        tr_hsum h u h00 hz hrec hF0, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, E1, coeff_mk,
        if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    rw [hR, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.finsetSum_coeff, tr_cF h hz,
      tr_cF h hz]
    have hS : ∑ k ∈ Finset.range n, (∑ l ∈ Finset.range (k + 1), Polynomial.C (ee h k l) *
          (gm l * coeff (n - k) (Fh h) + coeff (n - k) (Pl (Rfun (ev1 (Fh h))) l * Dfun (Fh h)))).coeff r =
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), ((h k l : ℚ) - h k (l + 1)) *
          ∑ j ∈ Finset.range (l + 1), (u (l - j) (n - k) (r - j) : ℚ) -
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), ((h k l : ℚ) - h k (l + 1)) *
          ∑ j ∈ Finset.range (l + 1), (u (l - j) (n - k) (r + 1 - j) : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_C_mul, hQ k hk l, ee, ← mul_sub, ← Finset.sum_sub_distrib]
    have hI : ((if r = n + 1 then (1 : ℚ) else (h n r : ℚ)) -
        (if r = n then (1 : ℚ) else (h n (r + 1) : ℚ))) =
        ee h n r + (Polynomial.X ^ (n + 1) - Polynomial.X ^ n : P).coeff r := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, ee]
      by_cases h1 : r = n + 1
      · subst h1
        simp [hz n (n + 1) (by omega), hz n (n + 2) (by omega)]
      · by_cases h2 : r = n
        · subst h2
          simp [hz r (r + 1) (by omega)]
          ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          ring
    rw [hS, ee, hrec n r, hrec n (r + 1)]
    push_cast
    linear_combination hI

end A022558H4


/-! Sub-lemma (B) of H4: an explicit solution of the fixed point equation `F = RHS F`.
`F* = B (t^2+1 - (t-1)(t-1-2y) s/(1+2y)) / (2t)` with `y = x(1+2y)^2`, `s^2 = (1-ty)/(1-tx)`,
`B = (1+2y)^2/(1+y)^3`. -/

namespace A022558H4

namespace Expl

section EvalInfra

theorem ps_eq_of_dvd {A : Type*} [CommRing A] {a b : PowerSeries A}
    (h : ∀ N : ℕ, (PowerSeries.X : PowerSeries A) ^ (N + 1) ∣ a - b) : a = b := by
  ext N
  have := (PowerSeries.X_pow_dvd_iff.mp (h N)) N (Nat.lt_succ_self N)
  rw [map_sub] at this
  exact sub_eq_zero.mp this

theorem coeff_xsum (Y : ℕ → S) (N : ℕ) :
    PowerSeries.coeff N (xsum Y) = ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff (N - k) (Y k) := by
  simp [xsum]

theorem xsum_trunc (Y : ℕ → S) (N : ℕ) :
    (PowerSeries.X : S) ^ (N + 1) ∣
      xsum Y - ∑ k ∈ Finset.range (N + 1), PowerSeries.X ^ k * Y k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_xsum, map_sum]
  simp only [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  have hf : (Finset.range (N + 1)).filter (fun k => k ≤ m) = Finset.range (m + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, sub_self]

theorem xsum_mul_left (Z : S) (Y : ℕ → S) : xsum (fun k => Z * Y k) = Z * xsum Y := by
  apply ps_eq_of_dvd
  intro N
  have h1 := xsum_trunc (fun k => Z * Y k) N
  have h2 := Dvd.dvd.mul_left (xsum_trunc Y N) Z
  have h3 : xsum (fun k => Z * Y k) - Z * xsum Y =
      (xsum (fun k => Z * Y k) - ∑ k ∈ Finset.range (N + 1), PowerSeries.X ^ k * (Z * Y k)) -
        Z * (xsum Y - ∑ k ∈ Finset.range (N + 1), PowerSeries.X ^ k * Y k) := by
    rw [mul_sub, Finset.mul_sum]
    have : ∑ k ∈ Finset.range (N + 1), PowerSeries.X ^ k * (Z * Y k) =
        ∑ k ∈ Finset.range (N + 1), Z * (PowerSeries.X ^ k * Y k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [h3]
  exact dvd_sub h1 h2

theorem xsum_add (Y Z : ℕ → S) : xsum (fun k => Y k + Z k) = xsum Y + xsum Z := by
  ext N; simp [coeff_xsum, Finset.sum_add_distrib]

theorem xsum_sub (Y Z : ℕ → S) : xsum (fun k => Y k - Z k) = xsum Y - xsum Z := by
  ext N; simp [coeff_xsum, Finset.sum_sub_distrib]

theorem xsum_C (F : S) : xsum (fun k => PowerSeries.C (PowerSeries.coeff k F)) = F := by
  ext N
  rw [coeff_xsum]
  simp only [PowerSeries.coeff_C]
  rw [Finset.sum_eq_single N]
  · simp
  · intro k hk hkN
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

/-- evaluation `t ↦ R` -/
noncomputable def evFun (R : S) (F : S) : S :=
  xsum fun k => Polynomial.aeval R (PowerSeries.coeff k F)

noncomputable def PsiR (R : S) : Polynomial P →+* S :=
  Polynomial.eval₂RingHom (Polynomial.aeval R).toRingHom PowerSeries.X

theorem PsiR_trunc (R F : S) (N : ℕ) :
    PsiR R (PowerSeries.trunc (N + 1) F) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.X ^ k * Polynomial.aeval R (PowerSeries.coeff k F) := by
  rw [PowerSeries.trunc_apply, map_sum, Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [PsiR, Polynomial.eval₂_monomial, mul_comm]

theorem poly_sub_trunc_dvd (p : Polynomial P) (n : ℕ) :
    (Polynomial.X : Polynomial P) ^ n ∣ p - PowerSeries.trunc n (p : S) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]

theorem evFun_cong (R F : S) (N : ℕ) :
    (PowerSeries.X : S) ^ (N + 1) ∣ evFun R F - PsiR R (PowerSeries.trunc (N + 1) F) := by
  rw [PsiR_trunc]; exact xsum_trunc _ N

theorem evFun_mul (R F G : S) : evFun R (F * G) = evFun R F * evFun R G := by
  apply ps_eq_of_dvd
  intro N
  set p : Polynomial P := PowerSeries.trunc (N + 1) F * PowerSeries.trunc (N + 1) G
  have h1 := evFun_cong R (F * G) N
  have h2 := evFun_cong R F N
  have h3 := evFun_cong R G N
  have h4 : (PowerSeries.X : S) ^ (N + 1) ∣
      PsiR R p - PsiR R (PowerSeries.trunc (N + 1) (F * G)) := by
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← map_sub,
      show ((PowerSeries.trunc (N + 1) F : S) * (PowerSeries.trunc (N + 1) G : S)) = (p : S) from by
        simp [p, Polynomial.coe_mul]]
    obtain ⟨q, hq⟩ := poly_sub_trunc_dvd p (N + 1)
    rw [hq, map_mul, map_pow]
    simp [PsiR]
  have e : evFun R (F * G) - evFun R F * evFun R G =
      (evFun R (F * G) - PsiR R (PowerSeries.trunc (N + 1) (F * G))) -
      (PsiR R p - PsiR R (PowerSeries.trunc (N + 1) (F * G))) -
      (evFun R F - PsiR R (PowerSeries.trunc (N + 1) F)) * evFun R G -
      PsiR R (PowerSeries.trunc (N + 1) F) *
        (evFun R G - PsiR R (PowerSeries.trunc (N + 1) G)) := by
    simp only [p, map_mul]; ring
  rw [e]
  exact dvd_sub (dvd_sub (dvd_sub h1 h4) (Dvd.dvd.mul_right h2 _)) (Dvd.dvd.mul_left h3 _)

theorem evFun_add (R F G : S) : evFun R (F + G) = evFun R F + evFun R G := by
  unfold evFun
  rw [← xsum_add]
  simp [map_add]

theorem evFun_C (R : S) (p : P) : evFun R (PowerSeries.C p) = Polynomial.aeval R p := by
  ext N
  rw [evFun, coeff_xsum]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro k hk hk0
    simp [PowerSeries.coeff_C, hk0]
  · simp

theorem evFun_X (R : S) : evFun R PowerSeries.X = PowerSeries.X := by
  ext N
  rw [evFun, coeff_xsum]
  rcases N with _ | N
  · simp [PowerSeries.coeff_X]
  · rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k hk hk1
      simp [PowerSeries.coeff_X, hk1]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

noncomputable def evR (R : S) : S →+* S where
  toFun := evFun R
  map_one' := by
    have := evFun_C R 1
    simpa using this
  map_mul' := evFun_mul R
  map_zero' := by
    have := evFun_C R 0
    simpa using this
  map_add' := evFun_add R

theorem evR_apply (R F : S) : evR R F = evFun R F := rfl

theorem evR_t (R : S) : evR R tS = R := by
  rw [evR_apply, tS, evFun_C]; simp

theorem evR_X (R : S) : evR R PowerSeries.X = PowerSeries.X := evFun_X R

theorem algebraMap_QS (c : ℚ) : algebraMap ℚ S c = PowerSeries.C (Polynomial.C c) := by
  rw [PowerSeries.algebraMap_apply]
  simp

theorem evR_liftC (R : S) (a : Q) : evR R (liftC a) = liftC a := by
  ext N
  rw [evR_apply, evFun, coeff_xsum]
  simp only [liftC, PowerSeries.coeff_map, Polynomial.aeval_C, algebraMap_QS]
  rw [Finset.sum_eq_single N]
  · simp [PowerSeries.coeff_C]
  · intro k hk hkN
    rw [Finset.mem_range] at hk
    simp [PowerSeries.coeff_C, show N - k ≠ 0 by omega]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

theorem constantCoeff_evR (R F : S) :
    PowerSeries.constantCoeff (evR R F) =
      Polynomial.aeval (PowerSeries.constantCoeff R) (PowerSeries.constantCoeff F) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, evR_apply, evFun, coeff_xsum]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff]
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

end EvalInfra

section Identities

theorem gm_mul (l : ℕ) : (Polynomial.X - 1) * gm l = Polynomial.X ^ (l + 1) - 1 := by
  rw [gm, mul_comm, geom_sum_mul]

theorem geomtr_add (p q : P) : geomtr (p + q) = geomtr p + geomtr q := by
  unfold geomtr
  rw [Polynomial.sum_add_index] <;> intros <;> simp [add_mul]

theorem geomtr_monomial (n : ℕ) (a : ℚ) : geomtr (Polynomial.monomial n a) = Polynomial.C a * gm n := by
  unfold geomtr
  rw [Polynomial.sum_monomial_index]; simp

theorem geomtr_id (p : P) :
    (Polynomial.X - 1) * geomtr p = Polynomial.X * p - Polynomial.C (p.eval 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [geomtr_add, mul_add, hp, hq, Polynomial.eval_add, Polynomial.C_add]; ring
  | monomial n a =>
    rw [geomtr_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    calc (Polynomial.X - 1) * (Polynomial.C a * gm n)
        = Polynomial.C a * ((Polynomial.X - 1) * gm n) := by ring
      _ = _ := by rw [gm_mul]; simp; ring

theorem Gs_id (F : S) : (tS - 1) * Gs F = tS * F - liftC (ev1 F) := by
  ext k
  have h1 : (tS - 1 : S) = PowerSeries.C (Polynomial.X - 1) := by simp [tS]
  rw [h1, PowerSeries.coeff_C_mul, Gs, PowerSeries.coeff_mk, geomtr_id, map_sub, tS,
    PowerSeries.coeff_C_mul]
  simp [liftC, ev1, PowerSeries.coeff_map]

theorem Sg_mul (R : S) (i : ℕ) : (R - 1) * Sg R i = R ^ i - 1 := by
  rw [Sg, mul_comm, geom_sum_mul]

theorem Pl_id (R : S) (n : ℕ) :
    (R - 1) * (R - tS) * (tS - 1) * Pl R n =
      (tS - 1) * R ^ (n + 1) - (R - 1) * tS ^ (n + 1) + (R - tS) := by
  induction n with
  | zero => simp [Pl]; ring
  | succ n ih =>
    rw [Pl]
    have h := Sg_mul R (n + 1)
    linear_combination (R - tS) * (tS - 1) * h + tS * ih

theorem Ptr_add (R : S) (p q : P) : Ptr R (p + q) = Ptr R p + Ptr R q := by
  unfold Ptr
  rw [Polynomial.sum_add_index] <;> intros <;> simp [add_mul]

theorem Ptr_monomial (R : S) (n : ℕ) (a : ℚ) :
    Ptr R (Polynomial.monomial n a) = PowerSeries.C (Polynomial.C a) * Pl R n := by
  unfold Ptr
  rw [Polynomial.sum_monomial_index]; simp

theorem Ptr_id (R : S) (p : P) :
    (R - 1) * (R - tS) * (tS - 1) * Ptr R p =
      (tS - 1) * R * Polynomial.aeval R p - (R - 1) * tS * PowerSeries.C p +
        (R - tS) * PowerSeries.C (Polynomial.C (p.eval 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Ptr_add, mul_add, hp, hq, map_add, map_add, Polynomial.eval_add, Polynomial.C_add,
      map_add]; ring
  | monomial n a =>
    rw [Ptr_monomial]
    have hP := Pl_id R n
    have e1 : Polynomial.aeval R (Polynomial.monomial n a) = PowerSeries.C (Polynomial.C a) * R ^ n := by
      rw [Polynomial.aeval_monomial, algebraMap_QS]
    have e2 : (PowerSeries.C (Polynomial.monomial n a) : S) = PowerSeries.C (Polynomial.C a) * tS ^ n := by
      rw [tS, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [e1, e2]
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    linear_combination PowerSeries.C (Polynomial.C a) * hP

theorem Phi_id (R F : S) :
    (R - 1) * (R - tS) * (tS - 1) * Phi R F =
      (tS - 1) * R * evR R F - (R - 1) * tS * F + (R - tS) * liftC (ev1 F) := by
  rw [Phi, ← xsum_mul_left]
  simp_rw [Ptr_id]
  rw [xsum_add, xsum_sub, xsum_mul_left, xsum_mul_left, xsum_mul_left, xsum_C]
  have : xsum (fun k => PowerSeries.C (Polynomial.C (Polynomial.eval 1 (PowerSeries.coeff k F)))) =
      liftC (ev1 F) := by
    conv_rhs => rw [← xsum_C (liftC (ev1 F))]
    congr 1
  rw [this]
  rfl

theorem Dfun_id (F : S) (h0 : PowerSeries.coeff 0 F = 1) :
    PowerSeries.X * Dfun F = F - 1 - PowerSeries.X * (1 + tS) * F + PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
    simp [h0]
  · rw [PowerSeries.coeff_succ_X_mul, Dfun, PowerSeries.coeff_mk, map_add, map_sub, map_sub,
      mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    have : (1 + tS : S) = PowerSeries.C (1 + Polynomial.X) := by simp [tS]
    rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    rcases n with _ | n <;> simp

theorem E1_id : (1 - tS * PowerSeries.X) * E1 = PowerSeries.X * (tS - 1) := by
  refine PowerSeries.ext fun n => ?_
  have h1 : (tS - 1 : S) = PowerSeries.C (Polynomial.X - 1) := by simp [tS]
  rw [h1, sub_mul, one_mul, map_sub, mul_assoc, tS, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [E1]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    rcases n with _ | n
    · simp [E1]
    · simp [E1, pow_succ]; ring

def QeG {A : Type*} [CommRing A] (t X F B R K : A) : A :=
  (R - 1) * (R - t) * (t - 1) * (1 - t * X) * (F - 1 - X * F) -
    (R - 1) * (R - t) * (t - 1) * X * (t - 1) -
    (R - 1) * (R - t) * (1 - t * X) * (F - 1) * X * (t * F - B) -
    (1 - t * X) * ((t - 1) * R * K - (R - 1) * t * F + (R - t) * B) *
      (F - 1 - X * (1 + t) * F + X)

theorem QeG_expand {A : Type*} [CommRing A] (t X F B R K : A) :
    QeG t X F B R K = (t * (R - 1) * (X * t - 1) * (R * X + X - 1)) * F ^ 2 +
      ((X*t - 1)*(-B*R^2*X + B*R + B*X*t^2 - B*t - K*R*X*t^2 + K*R*X + K*R*t - K*R - R^2*X - R^2*t
        + R^2 + R*X + R*t^2 + R*t - R - t^2)) * F +
      (B*R^2*X^2*t - B*R^2*X - B*R*X^2*t^2 + B*R + B*X*t^2 - B*t + K*R*X^2*t^2 - K*R*X^2*t
        - K*R*X*t^2 + K*R*X + K*R*t - K*R + R^2*X*t - R^2*X - R^2*t + R^2 - R*X*t^2 + R*X
        + R*t^2 - R + X*t^2 - X*t - t^2 + t) := by
  unfold QeG; ring

noncomputable def Qe (F B R K : S) : S := QeG tS PowerSeries.X F B R K

theorem M_RHS (F : S) (h0 : PowerSeries.coeff 0 F = 1) :
    (Rfun (ev1 F) - 1) * (Rfun (ev1 F) - tS) * (tS - 1) * (1 - tS * PowerSeries.X) * (F - RHS F) =
      Qe F (liftC (ev1 F)) (Rfun (ev1 F)) (evR (Rfun (ev1 F)) F) := by
  set R := Rfun (ev1 F)
  have hG := Gs_id F
  have hP := Phi_id R F
  have hD := Dfun_id F h0
  have hE := E1_id
  unfold RHS Qe QeG
  linear_combination (-(R - 1) * (R - tS) * (tS - 1)) * hE +
    (-(R - 1) * (R - tS) * (1 - tS * PowerSeries.X) * PowerSeries.X * (F - 1)) * hG +
    (-(1 - tS * PowerSeries.X) * PowerSeries.X * Dfun F) * hP +
    (-(1 - tS * PowerSeries.X) * ((tS - 1) * R * evR R F - (R - 1) * tS * F + (R - tS) * liftC (ev1 F))) * hD

end Identities


section FieldLemmas
variable {K : Type*} [Field K]

theorem ex_fa2 (t y X R : K) (hu : 1 + 2 * y ≠ 0) (hq : y ^ 2 - y - 1 ≠ 0)
    (hX : X = y / (1 + 2 * y) ^ 2) (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1)) :
    t * (R - 1) * (X * t - 1) * (R * X + X - 1) =
      -(y * (4*y^2 - y - 2) / (y ^ 2 - y - 1) ^ 2) * (t * (1 + y) ^ 3 * ((1 + 2 * y) ^ 2 - t * y) /
        (1 + 2 * y) ^ 4) := by
  subst hX hR
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fa1 (t y X B R Kk : K) (hu : 1 + 2 * y ≠ 0) (hq : y ^ 2 - y - 1 ≠ 0)
    (hy1 : 1 + y ≠ 0) (hym : y - 1 ≠ 0)
    (hX : X = y / (1 + 2 * y) ^ 2) (hB : B = (1 + 2 * y) ^ 2 / (1 + y) ^ 3)
    (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1))
    (hK : Kk = (4*y^7+7*y^6-4*y^5-11*y^4-4*y^3+4*y^2+4*y+1) / ((y - 1) * (1 + y) ^ 3 * (y ^ 2 - y - 1))) :
    (X*t - 1)*(-B*R^2*X + B*R + B*X*t^2 - B*t - Kk*R*X*t^2 + Kk*R*X + Kk*R*t - Kk*R - R^2*X - R^2*t
        + R^2 + R*X + R*t^2 + R*t - R - t^2) =
      (y * (4*y^2 - y - 2) / (y ^ 2 - y - 1) ^ 2) * ((t ^ 2 + 1) * ((1 + 2 * y) ^ 2 - t * y) /
        (1 + 2 * y) ^ 2) := by
  subst hX hB hR hK
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fa0 (t y X B R Kk : K) (hu : 1 + 2 * y ≠ 0) (hq : y ^ 2 - y - 1 ≠ 0)
    (hy1 : 1 + y ≠ 0) (hym : y - 1 ≠ 0)
    (hX : X = y / (1 + 2 * y) ^ 2) (hB : B = (1 + 2 * y) ^ 2 / (1 + y) ^ 3)
    (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1))
    (hK : Kk = (4*y^7+7*y^6-4*y^5-11*y^4-4*y^3+4*y^2+4*y+1) / ((y - 1) * (1 + y) ^ 3 * (y ^ 2 - y - 1))) :
    B*R^2*X^2*t - B*R^2*X - B*R*X^2*t^2 + B*R + B*X*t^2 - B*t + Kk*R*X^2*t^2 - Kk*R*X^2*t
        - Kk*R*X*t^2 + Kk*R*X + Kk*R*t - Kk*R + R^2*X*t - R^2*X - R^2*t + R^2 - R*X*t^2 + R*X
        + R*t^2 - R + X*t^2 - X*t - t^2 + t =
      -(y * (4*y^2 - y - 2) / (y ^ 2 - y - 1) ^ 2) *
        ((t^2*y^3 + 3*t^2*y^2 + 2*t^2*y + t^2 - 2*t*y^3 - 2*t*y^2 - 2*t*y - t + y^3 + 3*y^2 + 3*y + 1) /
        (1 + y) ^ 3) := by
  subst hX hB hR hK
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fbracket [CharZero K] (t y s f : K) (ht : t ≠ 0) (hu : 1 + 2 * y ≠ 0) (hy1 : 1 + y ≠ 0)
    (hs : s ^ 2 * (1 - t * (y / (1 + 2 * y) ^ 2)) = 1 - t * y)
    (hf : f = (1 + 2 * y) * ((t ^ 2 + 1) * (1 + 2 * y) - (t - 1) * (t - 1 - 2 * y) * s) /
      (2 * t * (1 + y) ^ 3)) :
    -(t * (1 + y) ^ 3 * ((1 + 2 * y) ^ 2 - t * y) / (1 + 2 * y) ^ 4) * f ^ 2 +
      ((t ^ 2 + 1) * ((1 + 2 * y) ^ 2 - t * y) / (1 + 2 * y) ^ 2) * f -
      ((t^2*y^3 + 3*t^2*y^2 + 2*t^2*y + t^2 - 2*t*y^3 - 2*t*y^2 - 2*t*y - t + y^3 + 3*y^2 + 3*y + 1) /
        (1 + y) ^ 3) = 0 := by
  linear_combination (norm := skip) (-(t - 1) ^ 2 * (t - 1 - 2 * y) ^ 2 / (4 * t * (1 + y) ^ 3)) * hs
  subst hf
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fsigma (y X R : K) (hu : 1 + 2 * y ≠ 0) (hq : y ^ 2 - y - 1 ≠ 0)
    (hX : X = y / (1 + 2 * y) ^ 2) (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1)) :
    (1 - 2 * y ^ 2) ^ 2 * (1 - R * X) = 1 - R * y := by
  subst hX hR
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fK (y B R Kk : K) (hu : 1 + 2 * y ≠ 0) (hq : y ^ 2 - y - 1 ≠ 0)
    (hy1 : 1 + y ≠ 0) (hym : y - 1 ≠ 0) (hB : B = (1 + 2 * y) ^ 2 / (1 + y) ^ 3)
    (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1))
    (hK : Kk = (4*y^7+7*y^6-4*y^5-11*y^4-4*y^3+4*y^2+4*y+1) / ((y - 1) * (1 + y) ^ 3 * (y ^ 2 - y - 1))) :
    2 * (1 + 2 * y) * R * Kk = B * ((R ^ 2 + 1) * (1 + 2 * y) - (R - 1) * (R - 1 - 2 * y) * (1 - 2 * y ^ 2)) := by
  subst hB hR hK
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fquad (y X B : K) (hu : 1 + 2 * y ≠ 0) (hy1 : 1 + y ≠ 0)
    (hX : X = y / (1 + 2 * y) ^ 2) (hB : B = (1 + 2 * y) ^ 2 / (1 + y) ^ 3) :
    (1 + X) ^ 3 * B ^ 2 - (1 + 20 * X - 8 * X ^ 2) * B + 16 * X = 0 := by
  subst hX hB
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fRrel (y X B R : K) (hu : 1 + 2 * y ≠ 0) (hq : y ^ 2 - y - 1 ≠ 0) (hy1 : 1 + y ≠ 0)
    (hX : X = y / (1 + 2 * y) ^ 2) (hB : B = (1 + 2 * y) ^ 2 / (1 + y) ^ 3)
    (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1)) :
    R * X * (B - 1) = B - 1 - X - X * (B - 1) := by
  subst hX hB hR
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  have hu2 : 1 + y * 2 ≠ 0 := by intro h; apply hu; linear_combination h
  field_simp
  ring

theorem ex_fRne (y R : K) (hq : y ^ 2 - y - 1 ≠ 0)
    (hR : R = (y - 1) * (1 + 2 * y) ^ 2 / (y ^ 2 - y - 1)) :
    (R - 1) * (y ^ 2 - y - 1) = y * (4 * y ^ 2 - y - 2) := by
  subst hR
  have hq2 : y * (y - 1) - 1 ≠ 0 := by intro h; apply hq; linear_combination h
  field_simp
  ring

end FieldLemmas

section SeriesObjects

def uCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => 2 * ∑ i ∈ Finset.range (n + 1),
      if _hi : i < n + 1 then uCoeff i * uCoeff (n - i) else 0

theorem uCoeff_succ (n : ℕ) :
    uCoeff (n + 1) = 2 * ∑ i ∈ Finset.range (n + 1), uCoeff i * uCoeff (n - i) := by
  simp only [uCoeff]
  congr 1
  exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)

noncomputable def uQ : Q := PowerSeries.mk uCoeff

theorem uQ_eq : uQ = 1 + 2 * PowerSeries.X * uQ ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [uQ, uCoeff]
  · rw [uQ, PowerSeries.coeff_mk, uCoeff_succ, map_add, PowerSeries.coeff_one, if_neg (by omega),
      zero_add, show (2 : Q) * PowerSeries.X * PowerSeries.mk uCoeff ^ 2 =
        PowerSeries.C 2 * (PowerSeries.X * PowerSeries.mk uCoeff ^ 2) by
          rw [← mul_assoc, (map_ofNat PowerSeries.C 2)],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk uCoeff) * PowerSeries.coeff j (PowerSeries.mk uCoeff))]
    simp [PowerSeries.coeff_mk]

noncomputable def yQ : Q := PowerSeries.X * uQ ^ 2

theorem uQ_y : uQ = 1 + 2 * yQ := by
  rw [yQ]; nth_rewrite 1 [uQ_eq]; ring

theorem yQ_rel : yQ = PowerSeries.X * (1 + 2 * yQ) ^ 2 := by
  rw [← uQ_y]; rfl

theorem const_uQ : PowerSeries.constantCoeff uQ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, uQ, PowerSeries.coeff_mk, uCoeff]

theorem const_yQ : PowerSeries.constantCoeff yQ = 0 := by
  simp [yQ]

theorem coeff1_yQ : PowerSeries.coeff 1 yQ = 1 := by
  rw [yQ, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    const_uQ, one_pow]

theorem yQ_ne : yQ ≠ 0 := by
  intro h
  have := coeff1_yQ
  rw [h, map_zero] at this
  exact zero_ne_one this

noncomputable def BQ : Q := uQ ^ 2 * ((1 + yQ) ^ 3)⁻¹

noncomputable def RQ : Q := (yQ - 1) * uQ ^ 2 * (yQ ^ 2 - yQ - 1)⁻¹

noncomputable def KQ : Q := (4*yQ^7+7*yQ^6-4*yQ^5-11*yQ^4-4*yQ^3+4*yQ^2+4*yQ+1) *
  ((yQ - 1) * (1 + yQ) ^ 3 * (yQ ^ 2 - yQ - 1))⁻¹

noncomputable def sigQ : Q := 1 - 2 * yQ ^ 2

theorem liftC_injective : Function.Injective liftC := by
  intro a b h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [liftC, PowerSeries.coeff_map] using this

abbrev KK := FractionRing S

noncomputable def iota : S →+* KK := algebraMap S KK

theorem iota_injective : Function.Injective iota := IsFractionRing.injective S KK

noncomputable def jq : Q →+* KK := iota.comp liftC

theorem jq_injective : Function.Injective jq := iota_injective.comp liftC_injective

instance : CharZero KK := by
  have hinj : Function.Injective (jq.comp (PowerSeries.C : ℚ →+* Q)) := by
    refine jq_injective.comp ?_
    intro a b h
    simpa using congrArg PowerSeries.constantCoeff h
  exact charZero_of_injective_ringHom hinj

theorem ps_ne_zero_of_const {A : Type*} [CommRing A] {a : PowerSeries A}
    (h : PowerSeries.constantCoeff a ≠ 0) : a ≠ 0 := by
  intro ha; rw [ha, map_zero] at h; exact h rfl

theorem jq_ne_zero {a : Q} (h : PowerSeries.constantCoeff a ≠ 0) : jq a ≠ 0 := by
  rw [Ne, ← map_zero jq]
  exact fun e => ps_ne_zero_of_const h (jq_injective e)

theorem jq_inv {a : Q} (h : PowerSeries.constantCoeff a ≠ 0) : jq (a⁻¹) = (jq a)⁻¹ := by
  have h1 : jq a * jq (a⁻¹) = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel a h, map_one]
  exact eq_inv_of_mul_eq_one_right h1

theorem iota_ne_zero {a : S} (h : a ≠ 0) : iota a ≠ 0 := by
  rw [Ne, ← map_zero iota]
  exact fun e => h (iota_injective e)

/-- image of `y` in the field -/
noncomputable def yK : KK := jq yQ

theorem c_one_y : PowerSeries.constantCoeff (1 + yQ) = 1 := by simp [const_yQ]
theorem c_q : PowerSeries.constantCoeff (yQ ^ 2 - yQ - 1) = -1 := by simp [const_yQ]
theorem c_dK : PowerSeries.constantCoeff ((yQ - 1) * (1 + yQ) ^ 3 * (yQ ^ 2 - yQ - 1)) = 1 := by
  simp [const_yQ]

theorem hu_K : 1 + 2 * yK ≠ 0 := by
  have := jq_ne_zero (a := uQ) (by rw [const_uQ]; exact one_ne_zero)
  rwa [uQ_y, map_add, map_one, map_mul, map_ofNat] at this

theorem hy1_K : 1 + yK ≠ 0 := by
  have := jq_ne_zero (a := 1 + yQ) (by rw [c_one_y]; exact one_ne_zero)
  rwa [map_add, map_one] at this

theorem hq_K : yK ^ 2 - yK - 1 ≠ 0 := by
  have := jq_ne_zero (a := yQ ^ 2 - yQ - 1) (by rw [c_q]; norm_num)
  rwa [map_sub, map_sub, map_one, map_pow] at this

theorem hym_K : yK - 1 ≠ 0 := by
  have := jq_ne_zero (a := yQ - 1) (by simp [const_yQ])
  rwa [map_sub, map_one] at this

theorem jq_X : jq PowerSeries.X = yK / (1 + 2 * yK) ^ 2 := by
  have h := congrArg jq yQ_rel
  rw [map_mul, map_pow, map_add, map_one, map_mul, map_ofNat] at h
  rw [eq_div_iff (pow_ne_zero 2 hu_K)]
  exact h.symm

theorem jq_B : jq BQ = (1 + 2 * yK) ^ 2 / (1 + yK) ^ 3 := by
  rw [BQ, map_mul, jq_inv (by rw [map_pow, c_one_y]; norm_num), uQ_y]
  simp [yK, div_eq_mul_inv, map_ofNat jq]

theorem jq_R : jq RQ = (yK - 1) * (1 + 2 * yK) ^ 2 / (yK ^ 2 - yK - 1) := by
  rw [RQ, map_mul, jq_inv (by rw [c_q]; norm_num), uQ_y]
  simp [yK, div_eq_mul_inv, map_ofNat jq]

theorem jq_K : jq KQ = (4*yK^7+7*yK^6-4*yK^5-11*yK^4-4*yK^3+4*yK^2+4*yK+1) /
    ((yK - 1) * (1 + yK) ^ 3 * (yK ^ 2 - yK - 1)) := by
  rw [KQ, map_mul, jq_inv (by rw [c_dK]; norm_num)]
  simp [yK, div_eq_mul_inv, map_ofNat jq]

end SeriesObjects

section Construction

noncomputable def sqC (W : S) : ℕ → P
  | 0 => 1
  | n + 1 => Polynomial.C (1 / 2) * (PowerSeries.coeff (n + 1) W -
      ∑ i ∈ Finset.range n, if _h : i < n then sqC W (i + 1) * sqC W (n - i) else 0)

theorem sqC_succ (W : S) (n : ℕ) : sqC W (n + 1) = Polynomial.C (1 / 2) *
    (PowerSeries.coeff (n + 1) W - ∑ i ∈ Finset.range n, sqC W (i + 1) * sqC W (n - i)) := by
  rw [sqC]
  congr 2
  exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)

theorem sqrt_sq (W : S) (hW : PowerSeries.constantCoeff W = 1) :
    (PowerSeries.mk (sqC W)) ^ 2 = W := by
  refine PowerSeries.ext fun n => ?_
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (PowerSeries.mk (sqC W)) * PowerSeries.coeff j (PowerSeries.mk (sqC W)))]
  rcases n with _ | n
  · simp [sqC, hW]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
    rw [sqC_succ]
    have h2 : (2 : P) * Polynomial.C (1 / 2) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num
    have h0 : sqC W 0 = 1 := by rw [sqC]
    rw [h0]
    linear_combination (PowerSeries.coeff (n + 1) W -
      ∑ i ∈ Finset.range n, sqC W (i + 1) * sqC W (n - i)) * h2

theorem cc_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map φ f) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

noncomputable def Yl : S := liftC yQ
noncomputable def Ul : S := liftC uQ

theorem Ul_eq : Ul = 1 + 2 * Yl := by
  rw [Ul, Yl, uQ_y, map_add, map_one, map_mul, map_ofNat]

theorem cc_liftC (a : Q) : PowerSeries.constantCoeff (liftC a) =
    Polynomial.C (PowerSeries.constantCoeff a) := cc_map _ _

theorem cc_tS : PowerSeries.constantCoeff tS = Polynomial.X := by simp [tS]

theorem cc_Yl : PowerSeries.constantCoeff Yl = 0 := by rw [Yl, cc_liftC, const_yQ, map_zero]

theorem cc_omt : PowerSeries.constantCoeff (1 - tS * PowerSeries.X) = (1 : P) := by
  simp [cc_tS]

noncomputable def Wsq : S :=
  (1 - tS * Yl) * PowerSeries.invOfUnit (1 - tS * PowerSeries.X) 1

noncomputable def sS : S := PowerSeries.mk (sqC Wsq)

theorem sS_rel : sS ^ 2 * (1 - tS * PowerSeries.X) = 1 - tS * Yl := by
  have hW : PowerSeries.constantCoeff Wsq = 1 := by
    rw [Wsq, map_mul]
    have h1 := congrArg PowerSeries.constantCoeff
      (PowerSeries.mul_invOfUnit (1 - tS * PowerSeries.X) 1 (by rw [cc_omt]; rfl))
    rw [map_mul, map_one, cc_omt, one_mul] at h1
    rw [h1, map_sub, map_one, map_mul, cc_Yl, mul_zero, sub_zero, mul_one]
  rw [sS, sqrt_sq Wsq hW, Wsq, mul_assoc,
    mul_comm (PowerSeries.invOfUnit _ _),
    PowerSeries.mul_invOfUnit (1 - tS * PowerSeries.X) 1 (by rw [cc_omt]; rfl), mul_one]

theorem cc_sS : PowerSeries.constantCoeff sS = 1 := by
  rw [sS, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, sqC]

noncomputable def NS : S := (tS ^ 2 + 1) * Ul - (tS - 1) * (tS - 1 - 2 * Yl) * sS

noncomputable def ev0 : S →+* Q := PowerSeries.map (Polynomial.evalRingHom 0)

theorem ev0_tS : ev0 tS = 0 := by
  ext n; simp [ev0, tS]

theorem ev0_liftC (a : Q) : ev0 (liftC a) = a := by
  ext n; simp [ev0, liftC, PowerSeries.coeff_map]

theorem ev0_X : ev0 PowerSeries.X = PowerSeries.X := by
  ext n; simp [ev0, PowerSeries.coeff_X]

theorem ev1_tS : ev1 tS = 1 := by
  ext n; simp [ev1, tS, PowerSeries.coeff_one]

theorem ev1_liftC (a : Q) : ev1 (liftC a) = a := by
  ext n; simp [ev1, liftC, PowerSeries.coeff_map]

theorem domQ {a b : Q} (ha : PowerSeries.constantCoeff a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left (ps_ne_zero_of_const ha)

theorem domS {a b : S} (ha : PowerSeries.constantCoeff a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left (ps_ne_zero_of_const ha)

theorem ev0_sS : ev0 sS = 1 := by
  have h := congrArg ev0 sS_rel
  simp only [map_mul, map_sub, map_pow, map_one, ev0_tS, zero_mul, sub_zero, mul_one] at h
  have hc : PowerSeries.constantCoeff (ev0 sS + 1) ≠ 0 := by
    rw [map_add, ev0, cc_map, cc_sS]; norm_num
  have h2 : (ev0 sS + 1) * (ev0 sS - 1) = 0 := by linear_combination h
  exact sub_eq_zero.mp (domQ hc h2)

theorem ev0_NS : ev0 NS = 0 := by
  rw [NS]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, ev0_tS, ev0_sS, Ul, Yl, ev0_liftC,
    map_ofNat]
  rw [uQ_y]; ring

noncomputable def NS' : S := PowerSeries.mk fun n => Polynomial.divX (PowerSeries.coeff n NS)

theorem tS_NS' : tS * NS' = NS := by
  refine PowerSeries.ext fun n => ?_
  rw [tS, PowerSeries.coeff_C_mul, NS', PowerSeries.coeff_mk]
  have h1 := Polynomial.divX_mul_X_add (PowerSeries.coeff n NS)
  have h0 : (PowerSeries.coeff n NS).coeff 0 = 0 := by
    have := congrArg (PowerSeries.coeff n) ev0_NS
    simpa [ev0, PowerSeries.coeff_map, Polynomial.coeff_zero_eq_eval_zero] using this
  rw [h0, map_zero, add_zero] at h1
  rw [mul_comm]; exact h1

noncomputable def Fst : S := liftC (BQ * (2 * uQ)⁻¹) * NS'

theorem c2u : PowerSeries.constantCoeff (2 * uQ) ≠ 0 := by
  rw [map_mul, const_uQ, mul_one, map_ofNat]; norm_num

theorem hFst : 2 * Ul * tS * Fst = liftC BQ * NS := by
  have e : 2 * Ul * tS * Fst = liftC (2 * uQ * (2 * uQ)⁻¹ * BQ) * (tS * NS') := by
    simp only [Fst, Ul, map_mul, map_ofNat]; ring
  rw [e, PowerSeries.mul_inv_cancel _ c2u, one_mul, tS_NS']

theorem BQ_rel : (1 + yQ) ^ 3 * BQ = uQ ^ 2 := by
  rw [BQ, mul_comm, mul_assoc, mul_comm _ ((1 + yQ) ^ 3),
    PowerSeries.mul_inv_cancel _ (by rw [map_pow, c_one_y]; norm_num), mul_one]

theorem cc_BQ : PowerSeries.constantCoeff BQ = 1 := by
  have h := congrArg PowerSeries.constantCoeff BQ_rel
  rw [map_mul, map_pow, map_pow, c_one_y, const_uQ] at h
  simpa using h

theorem ev1_Fst : ev1 Fst = BQ := by
  have h := congrArg ev1 hFst
  simp only [NS, Ul, Yl, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, ev1_tS,
    ev1_liftC] at h
  have h2 : (2 * uQ) * (ev1 Fst - BQ) = 0 := by linear_combination h
  exact sub_eq_zero.mp (domQ c2u h2)

theorem coeff0_Fst : PowerSeries.coeff 0 Fst = 1 := by
  have h := congrArg PowerSeries.constantCoeff hFst
  simp only [NS, Ul, Yl, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, cc_tS, cc_liftC,
    cc_sS, const_uQ, const_yQ, cc_BQ, map_zero, map_one] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  have h2 : (2 * Polynomial.X : P) * (PowerSeries.constantCoeff Fst - 1) = 0 := by
    linear_combination h
  have hne : (2 * Polynomial.X : P) ≠ 0 := by
    intro e
    have := congrArg (Polynomial.coeff · 1) e
    simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)

theorem quad_BQ : (1 + PowerSeries.X) ^ 3 * BQ ^ 2 -
    (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * BQ + 16 * PowerSeries.X = 0 := by
  apply jq_injective
  rw [map_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  exact ex_fquad yK _ _ hu_K hy1_K jq_X jq_B

end Construction


section Verification

theorem coeff1_mul (a b : Q) : PowerSeries.coeff 1 (a * b) =
    PowerSeries.coeff 0 a * PowerSeries.coeff 1 b + PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem coeff1_BQ : PowerSeries.coeff 1 BQ = 1 := by
  have h := congrArg (PowerSeries.coeff 1) BQ_rel
  have hy0 : PowerSeries.coeff 0 yQ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, const_yQ]
  have hu0 : PowerSeries.coeff 0 uQ = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, const_uQ]
  have hu1 : PowerSeries.coeff 1 uQ = 2 := by
    rw [uQ_y, map_add, PowerSeries.coeff_one, show (2 : Q) * yQ = PowerSeries.C 2 * yQ by
      rw [map_ofNat], PowerSeries.coeff_C_mul, coeff1_yQ]
    norm_num
  have hB0 : PowerSeries.coeff 0 BQ = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, cc_BQ]
  have h1y0 : PowerSeries.coeff 0 (1 + yQ) = 1 := by simp [const_yQ]
  have h1y1 : PowerSeries.coeff 1 (1 + yQ) = 1 := by simp [coeff1_yQ, PowerSeries.coeff_one]
  have hc0 : ∀ a b : Q, PowerSeries.coeff 0 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
    intro a b; simp [PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [pow_succ, pow_zero, one_mul, coeff1_mul, hc0, h1y0, h1y1, hu0, hu1, hB0] at h
  linarith

theorem X_bOf (B : Q) : PowerSeries.X * bOf B = B - PowerSeries.C (PowerSeries.coeff 0 B) := by
  ext n
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, bOf, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C,
      if_neg (by omega), sub_zero]

theorem cOf_eq (B : Q) : cOf B = bOf (bOf B) - bOf B := by
  ext n; simp [cOf, bOf]

theorem Rfun_BQ : Rfun BQ = liftC RQ := by
  have hb := X_bOf BQ
  have hbb := X_bOf (bOf BQ)
  have hb0 : PowerSeries.coeff 0 (bOf BQ) = 1 := by simp [bOf, coeff1_BQ]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, cc_BQ] at hb
  rw [hb0] at hbb
  have hrel : RQ * PowerSeries.X * (BQ - 1) = BQ - 1 - PowerSeries.X - PowerSeries.X * (BQ - 1) := by
    apply jq_injective
    simp only [map_mul, map_sub, map_one]
    exact ex_fRrel yK _ _ _ hu_K hq_K hy1_K jq_X jq_B jq_R
  have hc : cOf BQ = RQ * bOf BQ := by
    have h2 : (PowerSeries.X : Q) ^ 2 * (cOf BQ - RQ * bOf BQ) = 0 := by
      rw [cOf_eq]
      simp only [map_one] at hb hbb
      linear_combination PowerSeries.X * hbb + (1 - PowerSeries.X - RQ * PowerSeries.X) * hb - hrel
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 PowerSeries.X_ne_zero))
  rw [Rfun, hc, mul_assoc, PowerSeries.mul_inv_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hb0]; exact one_ne_zero), mul_one]

theorem iota_liftC (a : Q) : iota (liftC a) = jq a := rfl

theorem liftC_X : liftC PowerSeries.X = PowerSeries.X := by
  ext n; simp [liftC, PowerSeries.coeff_X]

theorem iota_X : iota PowerSeries.X = yK / (1 + 2 * yK) ^ 2 := by
  rw [← liftC_X, iota_liftC, jq_X]

theorem cc_RQ : PowerSeries.constantCoeff RQ = 1 := by
  have hq : (yQ ^ 2 - yQ - 1) * (yQ ^ 2 - yQ - 1)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [c_q]; norm_num)
  have h := congrArg PowerSeries.constantCoeff hq
  rw [map_mul, c_q, map_one] at h
  rw [RQ, map_mul, map_mul, map_pow, map_sub, map_one, const_yQ, const_uQ]
  linear_combination h

theorem RK_ne : jq RQ ≠ 0 := jq_ne_zero (by rw [cc_RQ]; exact one_ne_zero)

theorem tS_ne : tS ≠ 0 := by
  apply ps_ne_zero_of_const
  rw [cc_tS]; exact Polynomial.X_ne_zero

theorem sig_rel : sigQ ^ 2 * (1 - RQ * PowerSeries.X) = 1 - RQ * yQ := by
  apply jq_injective
  simp only [sigQ, map_mul, map_sub, map_one, map_pow, map_ofNat]
  exact ex_fsigma yK _ _ hu_K hq_K jq_X jq_R

theorem cc_sig : PowerSeries.constantCoeff sigQ = 1 := by simp [sigQ, const_yQ]

theorem evR_sS : evR (liftC RQ) sS = liftC sigQ := by
  let R := liftC RQ
  have h1 := congrArg (evR R) sS_rel
  simp only [map_mul, map_sub, map_one, map_pow, evR_t, evR_X, Yl, evR_liftC] at h1
  have h2 := congrArg liftC sig_rel
  simp only [map_mul, map_sub, map_one, map_pow, liftC_X] at h2
  have hc : PowerSeries.constantCoeff ((1 - R * PowerSeries.X) * (evR R sS + liftC sigQ)) ≠ 0 := by
    rw [map_mul, map_add, constantCoeff_evR, cc_sS, cc_liftC sigQ, cc_sig, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul]
    simp
  have h3 : ((1 - R * PowerSeries.X) * (evR R sS + liftC sigQ)) * (evR R sS - liftC sigQ) = 0 := by
    linear_combination h1 - h2
  exact sub_eq_zero.mp (domS hc h3)

theorem evR_Fst : evR (liftC RQ) Fst = liftC KQ := by
  have h := congrArg (evR (liftC RQ)) hFst
  simp only [NS, map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, evR_t, evR_sS, Ul, Yl,
    evR_liftC] at h
  apply iota_injective
  have h' := congrArg iota h
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, iota_liftC, uQ_y,
    sigQ, jq_B] at h'
  have hK := ex_fK yK (jq BQ) (jq RQ) (jq KQ) hu_K hq_K hy1_K hym_K jq_B jq_R jq_K
  rw [jq_B] at hK
  have e : (2 * (1 + 2 * yK) * jq RQ) * (iota (evR (liftC RQ) Fst) - jq KQ) = 0 := by
    simp only [yK] at h' hK ⊢
    linear_combination h' - hK
  rw [iota_liftC]
  refine sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ?_)
  exact mul_ne_zero (mul_ne_zero two_ne_zero hu_K) RK_ne

theorem iota_t_ne : iota tS ≠ 0 := iota_ne_zero tS_ne

theorem Qe_Fst : Qe Fst (liftC BQ) (liftC RQ) (liftC KQ) = 0 := by
  apply iota_injective
  rw [map_zero, Qe]
  have hmap : iota (QeG tS PowerSeries.X Fst (liftC BQ) (liftC RQ) (liftC KQ)) =
      QeG (iota tS) (iota PowerSeries.X) (iota Fst) (jq BQ) (jq RQ) (jq KQ) := by
    simp only [QeG, map_sub, map_mul, map_add, map_one, iota_liftC]
  rw [hmap, QeG_expand]
  have hs : (iota sS) ^ 2 * (1 - iota tS * (yK / (1 + 2 * yK) ^ 2)) = 1 - iota tS * yK := by
    have := congrArg iota sS_rel
    simp only [map_mul, map_sub, map_one, map_pow, iota_X, Yl, iota_liftC] at this
    exact this
  have h' := congrArg iota hFst
  simp only [NS, map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, Ul, Yl, iota_liftC, uQ_y]
    at h'
  have hne : (2 * (1 + 2 * yK) * iota tS) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hu_K) iota_t_ne
  have hf1 : iota Fst = jq BQ * ((iota tS ^ 2 + 1) * (1 + 2 * yK) -
      (iota tS - 1) * (iota tS - 1 - 2 * yK) * iota sS) / (2 * (1 + 2 * yK) * iota tS) := by
    rw [eq_div_iff hne]
    simp only [yK]
    linear_combination h'
  have hf : iota Fst = (1 + 2 * yK) * ((iota tS ^ 2 + 1) * (1 + 2 * yK) -
      (iota tS - 1) * (iota tS - 1 - 2 * yK) * iota sS) / (2 * iota tS * (1 + yK) ^ 3) := by
    rw [hf1, jq_B]
    have hu2 := hu_K
    have hy2 := hy1_K
    have ht := iota_t_ne
    field_simp
  have hb := ex_fbracket (iota tS) yK (iota sS) (iota Fst) iota_t_ne hu_K hy1_K hs hf
  rw [ex_fa2 (iota tS) yK _ (jq RQ) hu_K hq_K iota_X jq_R,
    ex_fa1 (iota tS) yK _ (jq BQ) (jq RQ) (jq KQ) hu_K hq_K hy1_K hym_K iota_X jq_B jq_R jq_K,
    ex_fa0 (iota tS) yK _ (jq BQ) (jq RQ) (jq KQ) hu_K hq_K hy1_K hym_K iota_X jq_B jq_R jq_K]
  linear_combination (yK * (4 * yK ^ 2 - yK - 2) / (yK ^ 2 - yK - 1) ^ 2) * hb

theorem Fst_fixed : Fst = RHS Fst := by
  have h := M_RHS Fst coeff0_Fst
  rw [ev1_Fst, Rfun_BQ, evR_Fst, Qe_Fst] at h
  have hR1 : liftC RQ - 1 ≠ 0 := by
    intro e
    have e2 := congrArg iota e
    rw [map_sub, map_one, iota_liftC, map_zero, sub_eq_zero] at e2
    have hr := ex_fRne yK (jq RQ) hq_K jq_R
    rw [e2, sub_self, zero_mul] at hr
    have hy : yK ≠ 0 := by
      rw [yK, Ne, ← map_zero jq]
      exact fun e => yQ_ne (jq_injective e)
    have h4 : 4 * yK ^ 2 - yK - 2 ≠ 0 := by
      have := jq_ne_zero (a := 4 * yQ ^ 2 - yQ - 2) (by
        rw [map_sub, map_sub, map_mul, map_pow, const_yQ, map_ofNat, map_ofNat]; norm_num)
      simpa [yK, map_ofNat] using this
    exact mul_ne_zero hy h4 hr.symm
  have hRt : liftC RQ - tS ≠ 0 := by
    apply ps_ne_zero_of_const
    rw [map_sub, cc_liftC, cc_RQ, cc_tS]
    intro e
    have := congrArg (Polynomial.eval 0) e
    simp at this
  have ht1 : tS - 1 ≠ 0 := by
    apply ps_ne_zero_of_const
    rw [map_sub, cc_tS, map_one]
    intro e
    have := congrArg (Polynomial.eval 0) e
    simp at this
  have htx : (1 - tS * PowerSeries.X : S) ≠ 0 := by
    apply ps_ne_zero_of_const
    rw [cc_omt]; exact one_ne_zero
  have hM := mul_ne_zero (mul_ne_zero (mul_ne_zero hR1 hRt) ht1) htx
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM)

theorem explicit_solution_aux : ∃ F : S, PowerSeries.coeff 0 F = 1 ∧ F = RHS F ∧
    (1 + PowerSeries.X) ^ 3 * (ev1 F) ^ 2 -
      (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * ev1 F + 16 * PowerSeries.X = 0 :=
  ⟨Fst, coeff0_Fst, Fst_fixed, by rw [ev1_Fst]; exact quad_BQ⟩

end Verification


end Expl

theorem explicit_solution' : ∃ F : S, PowerSeries.coeff 0 F = 1 ∧ F = RHS F ∧
    (1 + PowerSeries.X) ^ 3 * (ev1 F) ^ 2 -
      (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * ev1 F + 16 * PowerSeries.X = 0 :=
  Expl.explicit_solution_aux

end A022558H4


namespace A022558H4

open PowerSeries

section Uniq

lemma u_dvd_of_coeff {R : Type*} [CommRing R] (n : ℕ) (a b : PowerSeries R)
    (h : ∀ k < n, coeff k a = coeff k b) : (X : PowerSeries R) ^ n ∣ a - b := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, h k hk, sub_self]

lemma u_coeff_of_dvd {R : Type*} [CommRing R] (n : ℕ) (a b : PowerSeries R)
    (h : (X : PowerSeries R) ^ n ∣ a - b) : ∀ k < n, coeff k a = coeff k b := by
  rw [PowerSeries.X_pow_dvd_iff] at h
  intro k hk
  have := h k hk
  rw [map_sub] at this
  exact sub_eq_zero.mp this

lemma u_Gs (n : ℕ) (F F' : S) (h : (X : S) ^ n ∣ F - F') : (X : S) ^ n ∣ Gs F - Gs F' := by
  apply u_dvd_of_coeff
  intro k hk
  simp only [Gs, PowerSeries.coeff_mk, u_coeff_of_dvd n F F' h k hk]

lemma u_Dfun (n : ℕ) (F F' : S) (h : (X : S) ^ (n + 1) ∣ F - F') :
    (X : S) ^ n ∣ Dfun F - Dfun F' := by
  apply u_dvd_of_coeff
  intro k hk
  simp only [Dfun, PowerSeries.coeff_mk, u_coeff_of_dvd _ F F' h k (by omega),
    u_coeff_of_dvd _ F F' h (k + 1) (by omega)]

lemma u_ev1 (n : ℕ) (F F' : S) (h : (X : S) ^ n ∣ F - F') :
    (X : Q) ^ n ∣ ev1 F - ev1 F' := by
  have := map_dvd ev1 h
  rwa [map_pow, map_sub, ev1, PowerSeries.map_X] at this

lemma u_bOf (n : ℕ) (B B' : Q) (h : (X : Q) ^ (n + 1) ∣ B - B') :
    (X : Q) ^ n ∣ bOf B - bOf B' := by
  apply u_dvd_of_coeff
  intro k hk
  simp only [bOf, PowerSeries.coeff_mk, u_coeff_of_dvd _ B B' h (k + 1) (by omega)]

lemma u_cOf (n : ℕ) (B B' : Q) (h : (X : Q) ^ (n + 2) ∣ B - B') :
    (X : Q) ^ n ∣ cOf B - cOf B' := by
  apply u_dvd_of_coeff
  intro k hk
  simp only [cOf, PowerSeries.coeff_mk, u_coeff_of_dvd _ B B' h (k + 1) (by omega),
    u_coeff_of_dvd _ B B' h (k + 2) (by omega)]

lemma u_inv (n : ℕ) (b b' : Q) (hn : 1 ≤ n) (h : (X : Q) ^ n ∣ b - b') :
    (X : Q) ^ n ∣ b⁻¹ - b'⁻¹ := by
  have h0 : constantCoeff b = constantCoeff b' := by
    have := u_coeff_of_dvd n b b' h 0 (by omega)
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using this
  by_cases hb : constantCoeff b = 0
  · have e1 : b⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr hb
    have e2 : b'⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr (h0 ▸ hb)
    rw [e1, e2, sub_self]
    exact dvd_zero _
  · have hb' : constantCoeff b' ≠ 0 := h0 ▸ hb
    have m1 := PowerSeries.mul_inv_cancel b hb
    have m2 := PowerSeries.mul_inv_cancel b' hb'
    have key : b⁻¹ - b'⁻¹ = -(b⁻¹ * b'⁻¹) * (b - b') := by
      linear_combination (-b⁻¹) * m2 + b'⁻¹ * m1
    rw [key]
    exact dvd_mul_of_dvd_right h _

lemma u_Rfun (n : ℕ) (B B' : Q) (h : (X : Q) ^ (n + 2) ∣ B - B') :
    (X : S) ^ n ∣ Rfun B - Rfun B' := by
  have hb : (X : Q) ^ (n + 1) ∣ bOf B - bOf B' := u_bOf (n + 1) B B' h
  have hc : (X : Q) ^ n ∣ cOf B - cOf B' := u_cOf n B B' h
  have hi : (X : Q) ^ (n + 1) ∣ (bOf B)⁻¹ - (bOf B')⁻¹ := u_inv _ _ _ (by omega) hb
  have hi' : (X : Q) ^ n ∣ (bOf B)⁻¹ - (bOf B')⁻¹ :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) hi
  have hq : (X : Q) ^ n ∣ cOf B * (bOf B)⁻¹ - cOf B' * (bOf B')⁻¹ := by
    have e : cOf B * (bOf B)⁻¹ - cOf B' * (bOf B')⁻¹ =
        cOf B * ((bOf B)⁻¹ - (bOf B')⁻¹) + (cOf B - cOf B') * (bOf B')⁻¹ := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hi' _) (dvd_mul_of_dvd_left hc _)
  have := map_dvd liftC hq
  rwa [map_pow, map_sub, liftC, PowerSeries.map_X] at this

lemma u_pow (n : ℕ) (R R' : S) (h : (X : S) ^ n ∣ R - R') (a : ℕ) :
    (X : S) ^ n ∣ R ^ a - R' ^ a :=
  dvd_trans h (sub_dvd_pow_sub_pow R R' a)

lemma u_Sg (n : ℕ) (R R' : S) (h : (X : S) ^ n ∣ R - R') (i : ℕ) :
    (X : S) ^ n ∣ Sg R i - Sg R' i := by
  unfold Sg
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun a _ => u_pow n R R' h a

lemma u_Pl (n : ℕ) (R R' : S) (h : (X : S) ^ n ∣ R - R') (l : ℕ) :
    (X : S) ^ n ∣ Pl R l - Pl R' l := by
  induction l with
  | zero => simp [Pl]
  | succ l ih =>
    have e : Pl R (l + 1) - Pl R' (l + 1) = (Sg R (l + 1) - Sg R' (l + 1)) +
        tS * (Pl R l - Pl R' l) := by
      simp only [Pl]; ring
    rw [e]
    exact dvd_add (u_Sg n R R' h _) (dvd_mul_of_dvd_right ih _)

lemma u_Ptr (n : ℕ) (R R' : S) (h : (X : S) ^ n ∣ R - R') (p : P) :
    (X : S) ^ n ∣ Ptr R p - Ptr R' p := by
  unfold Ptr Polynomial.sum
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun l _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (u_Pl n R R' h l) _

lemma u_Ptr_one (R : S) : Ptr R 1 = 0 := by
  unfold Ptr
  rw [← Polynomial.C_1, Polynomial.sum_C_index] <;> simp [Pl]

lemma u_Phi (n : ℕ) (R R' F F' : S) (h0 : coeff 0 F = 1) (h0' : coeff 0 F' = 1)
    (hF : (X : S) ^ (n + 1) ∣ F - F') (hR : (X : S) ^ n ∣ R - R') :
    (X : S) ^ (n + 1) ∣ Phi R F - Phi R' F' := by
  apply u_dvd_of_coeff
  intro i hi
  simp only [Phi, xsum, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [h0, h0', u_Ptr_one, u_Ptr_one]
  · rw [u_coeff_of_dvd _ F F' hF k (by omega)]
    exact u_coeff_of_dvd n _ _ (u_Ptr n R R' hR _) _ (by omega)

lemma u_X_dvd_Phi (R F : S) (h0 : coeff 0 F = 1) : (X : S) ∣ Phi R F := by
  rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [Phi, xsum, PowerSeries.coeff_mk, zero_add, Finset.sum_range_one, h0, u_Ptr_one,
    map_zero]

lemma u_coeff_one (F : S) (h0 : coeff 0 F = 1) (hF : F = RHS F) :
    coeff 1 F = Polynomial.X := by
  have hs : (X : S) ∣ Gs F * (F - 1) + Phi (Rfun (ev1 F)) F * Dfun F := by
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left (u_X_dvd_Phi _ F h0) _)
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h0, sub_self]
  rw [PowerSeries.X_dvd_iff] at hs
  have e := congrArg (coeff 1) hF
  have hx : ∀ s : S, coeff 1 (X * s) = constantCoeff s := fun s => by
    simp
  rw [e, RHS, map_add, map_add, map_add, hx, hx, hs, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h0, E1, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  simp

lemma u_X_dvd_Dfun (F : S) (h0 : coeff 0 F = 1) (hF : F = RHS F) : (X : S) ∣ Dfun F := by
  rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [Dfun, PowerSeries.coeff_mk, zero_add, u_coeff_one F h0 hF, h0]
  simp

lemma u_step (n : ℕ) (F F' : S) (h0 : coeff 0 F = 1) (h0' : coeff 0 F' = 1)
    (hF : F = RHS F) (hF' : F' = RHS F') (h : (X : S) ^ (n + 2) ∣ F - F') :
    (X : S) ^ (n + 3) ∣ F - F' := by
  have hR : (X : S) ^ n ∣ Rfun (ev1 F) - Rfun (ev1 F') := u_Rfun n _ _ (u_ev1 _ F F' h)
  have h1 : (X : S) ^ (n + 1) ∣ F - F' := dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
  have hP : (X : S) ^ (n + 1) ∣ Phi (Rfun (ev1 F)) F - Phi (Rfun (ev1 F')) F' :=
    u_Phi n _ _ F F' h0 h0' h1 hR
  have hD : (X : S) ^ (n + 1) ∣ Dfun F - Dfun F' := u_Dfun _ F F' h
  have hG : (X : S) ^ (n + 2) ∣ Gs F - Gs F' := u_Gs _ F F' h
  obtain ⟨a, ha⟩ := u_X_dvd_Phi (Rfun (ev1 F)) F h0
  obtain ⟨d, hd⟩ := u_X_dvd_Dfun F' h0' hF'
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hD
  obtain ⟨g, hg⟩ := hG
  obtain ⟨f, hf⟩ := h
  have e : RHS F - RHS F' = X * (F - F') +
      X * (Gs F * (F - F') + (Gs F - Gs F') * (F' - 1) +
        (Phi (Rfun (ev1 F)) F * (Dfun F - Dfun F') +
          (Phi (Rfun (ev1 F)) F - Phi (Rfun (ev1 F')) F') * Dfun F')) := by
    simp only [RHS]; ring
  rw [hF, hF', e, hp, hq, hg, hf, ha, hd]
  exact ⟨f + (Gs F * f + g * (F' - 1) + (a * q + p * d)), by ring⟩

theorem uniqueness' (F F' : S) (h0 : PowerSeries.coeff 0 F = 1)
    (h0' : PowerSeries.coeff 0 F' = 1)
    (hF : F = RHS F) (hF' : F' = RHS F') : F = F' := by
  have base : (X : S) ^ 2 ∣ F - F' := by
    apply u_dvd_of_coeff
    intro k hk
    interval_cases k
    · rw [h0, h0']
    · rw [u_coeff_one F h0 hF, u_coeff_one F' h0' hF']
  have all : ∀ n : ℕ, (X : S) ^ (n + 2) ∣ F - F' := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact u_step n F F' h0 h0' hF hF' ih
  refine PowerSeries.ext fun n => ?_
  exact u_coeff_of_dvd _ F F' (all n) n (by omega)

end Uniq

end A022558H4


/-! Sub-lemma (D) of H4: the quadratic implies Bóna's recurrence. Certificate:
`(2Pa - Q) * L = 27 * E + (1 - 8x)(1 + x) * E'` and `(2Pa - Q)^2 = 4P * E + (1 - 8x)^3`,
where `E = P a^2 - Q a + 16x`, `P = (1+x)^3`, `Q = 1 + 20x - 8x^2`,
`L = (1 - 8x)(1 + x) a' + (15 - 12x) a - 16`. -/

namespace A022558H4

theorem quad_rec' (a : Q)
    (ha : (1 + PowerSeries.X) ^ 3 * a ^ 2 -
      (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * a + 16 * PowerSeries.X = 0) (k : ℕ) :
    ((k : ℚ) + 4) * PowerSeries.coeff (k + 4) a =
      (7 * (k : ℚ) + 6) * PowerSeries.coeff (k + 3) a +
        (8 * (k : ℚ) + 28) * PowerSeries.coeff (k + 2) a := by
  set X : Q := PowerSeries.X with hXdef
  let d := PowerSeries.derivative ℚ
  set a' := d a with ha'
  have hdX : d X = 1 := PowerSeries.derivative_X
  have hd1 : d 1 = 0 := Derivation.map_one_eq_zero d
  have hnum : ∀ n : ℕ, d (n : Q) = 0 := fun n => Derivation.map_natCast d n
  have h20 : d (20 : Q) = 0 := by simpa using hnum 20
  have h8 : d (8 : Q) = 0 := by simpa using hnum 8
  have h16 : d (16 : Q) = 0 := by simpa using hnum 16
  have hdE : d ((1 + X) ^ 3 * a ^ 2 - (1 + 20 * X - 8 * X ^ 2) * a + 16 * X) =
      a' * (2 * (1 + X) ^ 3 * a - (1 + 20 * X - 8 * X ^ 2)) + 3 * (1 + X) ^ 2 * a ^ 2 -
        (20 - 16 * X) * a + 16 := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hdX, hd1, h20, h8,
      h16, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hE' : a' * (2 * (1 + X) ^ 3 * a - (1 + 20 * X - 8 * X ^ 2)) + 3 * (1 + X) ^ 2 * a ^ 2 -
      (20 - 16 * X) * a + 16 = 0 := by rw [← hdE, ha, map_zero]
  have key : (2 * (1 + X) ^ 3 * a - (1 + 20 * X - 8 * X ^ 2)) *
      ((1 - 8 * X) * (1 + X) * a' + (15 - 12 * X) * a - 16) = 0 := by
    linear_combination (27 : Q) * ha + (1 - 8 * X) * (1 + X) * hE'
  have hsq : (2 * (1 + X) ^ 3 * a - (1 + 20 * X - 8 * X ^ 2)) ^ 2 = (1 - 8 * X) ^ 3 := by
    linear_combination (4 * (1 + X) ^ 3) * ha
  have hne : 2 * (1 + X) ^ 3 * a - (1 + 20 * X - 8 * X ^ 2) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    have := congrArg PowerSeries.constantCoeff hsq
    simp [hXdef] at this
  have hL : (1 - 8 * X) * (1 + X) * a' + (15 - 12 * X) * a - 16 = 0 :=
    (mul_eq_zero.mp key).resolve_left hne
  have hL' : a' - 7 * (X * a') - 8 * (X * (X * a')) + 15 * a - 12 * (X * a) - 16 = 0 := by
    rw [← hL]; ring
  have hL'' : a' - PowerSeries.C (7 : ℚ) * (X * a') - PowerSeries.C (8 : ℚ) * (X * (X * a')) +
      PowerSeries.C (15 : ℚ) * a - PowerSeries.C (12 : ℚ) * (X * a) - PowerSeries.C (16 : ℚ) = 0 := by
    rw [← hL']; simp only [map_ofNat]
  have cX : ∀ (f : Q) (n : ℕ), PowerSeries.coeff (n + 1) (X * f) = PowerSeries.coeff n f :=
    fun f n => PowerSeries.coeff_succ_X_mul n f
  have cD : ∀ n : ℕ, PowerSeries.coeff n a' = PowerSeries.coeff (n + 1) a * (n + 1) :=
    fun n => PowerSeries.coeff_derivative a n
  have hc := congrArg (PowerSeries.coeff (k + 3)) hL''
  simp only [map_sub, map_add, map_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, cX, cD]
    at hc
  norm_num at hc
  linear_combination hc

end A022558H4


namespace A022558H4

theorem H4_proof : OMA.R_oeis_a022558_R1_H2_R1.H4 := by
  intro h u h00 hz hrec hu hlin k
  obtain ⟨hF0, hFeq, hcoef⟩ := translation' h u h00 hz hrec hu hlin
  obtain ⟨F', hF0', hF'eq, hquad⟩ := explicit_solution'
  have heq : Fh h = F' := uniqueness' _ _ hF0 hF0' hFeq hF'eq
  rw [← heq] at hquad
  have hk := quad_rec' _ hquad k
  rw [hcoef, hcoef, hcoef] at hk
  exact_mod_cast hk

end A022558H4

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H4 := A022558H4.H4_proof
