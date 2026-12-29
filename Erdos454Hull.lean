/-
Erdos Problem #454 (Pomerance 1979): Convex-hull lower bound on prime gaps sums.

For a sequence a : Nat -> Nat (such as the primes p_1 = 2, p_2 = 3, ...),
define f(n) = min_{0 < i < n} (a(n + i) + a(n - i)).
Pomerance (1979) proved limsup_{n -> inf} (f(n) - 2 * p_n) >= 2.

This zero-import Lean 4.37.1 file proves:
1. `hull_depth_lower_bound`: Any rational supporting line below the graph of `a`
   on `[1, 2n-1] \ {n}` by vertical margin `d` forces
   `2 * a n + 2 * d <= a (n + i) + a (n - i)` for all `0 < i < n`.
2. `strict_hull_vertex_ge_two`: Parity lift showing that if `a k` is odd for all
   `k >= 2`, strict convexity at `n` on `0 < i < n - 1` plus margin >= 2 at the
   endpoint `i = n - 1` implies `2 * a n + 2 <= a (n + i) + a (n - i)` for all
   `0 < i < n`.
3. `exists_supporting_hull_vertex`: For any superlinear `a : Nat -> Nat` and any
   `M >= 2`, there exists `n >= M` with `2 * a n < a (n + i) + a (n - i)` for
   all `0 < i < n` and `2 * a n + 2 <= a (2 * n - 1) + a 1`.
4. `erdos454_limsup_ge_two`: Combining (2) and (3), for any superlinear sequence
   `a` that is odd from index 2 onward, infinitely many `n` satisfy
   `2 * a n + 2 <= a (n + i) + a (n - i)` for all `0 < i < n`.
-/

/-- If a rational line `(num / den) * (k - n) + a n + d` lies on or below `a k`
for every `k` in `[1, 2n - 1] \ {n}`, then every symmetric pair around `n`
satisfies `2 * a n + 2 * d <= a (n + i) + a (n - i)`. -/
theorem hull_depth_lower_bound (a : Nat → Nat) (n d : Nat) (num den : Int)
    (hden : 0 < den)
    (hsup : ∀ k : Nat, 1 ≤ k → k ≤ 2 * n - 1 → k ≠ n →
      num * ((k : Int) - (n : Int)) + den * ((a n : Int) + (d : Int)) ≤ den * (a k : Int)) :
    ∀ i : Nat, 0 < i → i < n → 2 * a n + 2 * d ≤ a (n + i) + a (n - i) := by
  intro i hi_pos hi_lt
  have h1 := hsup (n + i) (by omega) (by omega) (by omega)
  have h2 := hsup (n - i) (by omega) (by omega) (by omega)
  have hk1 : ((n + i : Nat) : Int) - (n : Int) = (i : Int) := by omega
  have hk2 : ((n - i : Nat) : Int) - (n : Int) = -(i : Int) := by omega
  rw [hk1] at h1
  rw [hk2] at h2
  have hsum : den * (2 * ((a n : Int) + (d : Int))) ≤
      den * ((a (n + i) : Int) + (a (n - i) : Int)) := by
    have hadd :
        (num * (i : Int) + den * ((a n : Int) + (d : Int))) +
        (num * (-(i : Int)) + den * ((a n : Int) + (d : Int))) ≤
        den * (a (n + i) : Int) + den * (a (n - i) : Int) :=
      Int.add_le_add h1 h2
    have hL :
        (num * (i : Int) + den * ((a n : Int) + (d : Int))) +
        (num * (-(i : Int)) + den * ((a n : Int) + (d : Int))) =
        den * (2 * ((a n : Int) + (d : Int))) := by
      rw [Int.mul_neg, Int.mul_left_comm den 2 _]
      omega
    have hR :
        den * (a (n + i) : Int) + den * (a (n - i) : Int) =
        den * ((a (n + i) : Int) + (a (n - i) : Int)) :=
      (Int.mul_add den (a (n + i) : Int) (a (n - i) : Int)).symm
    rw [hL, hR] at hadd
    exact hadd
  have hcancel : 2 * ((a n : Int) + (d : Int)) ≤ (a (n + i) : Int) + (a (n - i) : Int) :=
    Int.le_of_mul_le_mul_left hsum hden
  omega

/-- Parity lift: if `a k` is odd for all `k >= 2`, strict inequality
`2 * a n < a (n + i) + a (n - i)` for `0 < i < n - 1` plus the endpoint bound
`2 * a n + 2 <= a (2 * n - 1) + a 1` yields `2 * a n + 2 <= a (n + i) + a (n - i)`
for all `0 < i < n`. -/
theorem strict_hull_vertex_ge_two (a : Nat → Nat) (n : Nat)
    (hodd : ∀ k : Nat, k ≥ 2 → a k % 2 = 1)
    (hn : n ≥ 2)
    (hstrict : ∀ i : Nat, 0 < i → i < n - 1 → 2 * a n < a (n + i) + a (n - i))
    (hend : 2 * a n + 2 ≤ a (2 * n - 1) + a 1) :
    ∀ i : Nat, 0 < i → i < n → 2 * a n + 2 ≤ a (n + i) + a (n - i) := by
  intro i hi_pos hi_lt
  by_cases hlt : i < n - 1
  · have hlt' := hstrict i hi_pos hlt
    have ho1 := hodd (n + i) (by omega)
    have ho2 := hodd (n - i) (by omega)
    omega
  · have hi_eq : i = n - 1 := by omega
    subst hi_eq
    have hadd_eq : n + (n - 1) = 2 * n - 1 := by omega
    have hsub_eq : n - (n - 1) = 1 := by omega
    rw [hadd_eq, hsub_eq]
    exact hend

/-- Existence of the largest minimizer of `g : Nat -> Int` on `[1, 1 + len]`. -/
private theorem exists_largest_min_aux (g : Nat → Int) :
    ∀ len : Nat, ∃ n : Nat, 1 ≤ n ∧ n ≤ 1 + len ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 1 + len → g n ≤ g k) ∧
      (∀ k : Nat, n < k → k ≤ 1 + len → g n < g k) := by
  intro len
  induction len with
  | zero =>
    refine ⟨1, by omega, by omega, ?_, ?_⟩
    · intro k hk1 hk2
      have : k = 1 := by omega
      subst this
      exact Int.le_refl _
    · intro k hk1 hk2
      omega
  | succ len ih =>
    obtain ⟨n, hn1, hn2, hle, hgt⟩ := ih
    let m := 1 + (len + 1)
    by_cases hgm : g m ≤ g n
    · refine ⟨m, by omega, by omega, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hkm : k = m
        · subst hkm
          exact Int.le_refl _
        · have hk_le : k ≤ 1 + len := by omega
          exact Int.le_trans hgm (hle k hk1 hk_le)
      · intro k hk1 hk2
        omega
    · refine ⟨n, hn1, by omega, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hkm : k = m
        · subst hkm
          omega
        · exact hle k hk1 (by omega)
      · intro k hk1 hk2
        by_cases hkm : k = m
        · subst hkm
          omega
        · exact hgt k hk1 (by omega)

/-- For any superlinear `a : Nat -> Nat` and any `M >= 2`, there exists `n >= M`
that is a strict lower-convex-hull vertex of `a` with endpoint gap at least 2. -/
theorem exists_supporting_hull_vertex (a : Nat → Nat)
    (hsuper : ∀ C : Nat, ∃ N : Nat, ∀ k : Nat, k ≥ N → C * k ≤ a k)
    (M : Nat) (hM : M ≥ 2) :
    ∃ n : Nat, n ≥ M ∧
      (∀ i : Nat, 0 < i → i < n → 2 * a n < a (n + i) + a (n - i)) ∧
      2 * a n + 2 ≤ a (2 * n - 1) + a 1 := by
  let C : Nat := a M + 2
  obtain ⟨N0, hN0⟩ := hsuper (C + 1)
  let N : Nat := N0 + M + a M + 1
  let g : Nat → Int := fun k => (a k : Int) - (C : Int) * (k : Int)
  obtain ⟨n, hn_lo, hn_hi, hmin_le, hmin_gt⟩ := exists_largest_min_aux g N
  have hM_le_top : M ≤ 1 + N := by omega
  have hgn_le_gM : g n ≤ g M := hmin_le M (by omega) hM_le_top
  -- For every k with 1 <= k < M, g M + 2 <= g k.
  have hgM_margin : ∀ k : Nat, 1 ≤ k → k < M → g M + 2 ≤ g k := by
    intro k hk1 hk2
    have hmul : (C : Int) * (k : Int) + (C : Int) ≤ (C : Int) * (M : Int) := by
      have hsub : k + 1 ≤ M := by omega
      have h1 : C * (k + 1) ≤ C * M := Nat.mul_le_mul_left C hsub
      rw [Nat.mul_add, Nat.mul_one] at h1
      have h1i : ((C * k + C : Nat) : Int) ≤ ((C * M : Nat) : Int) := Int.ofNat_le.mpr h1
      omega
    dsimp [g, C] at hmul ⊢
    omega
  -- Therefore n >= M.
  have hn_ge_M : n ≥ M := by
    apply Classical.byContradiction
    intro hlt
    have hcontra := hgM_margin n hn_lo (by omega)
    omega
  -- For every k > n (including k > 1 + N), g n < g k.
  have hgt_all : ∀ k : Nat, n < k → g n < g k := by
    intro k hk
    by_cases hktop : k ≤ 1 + N
    · exact hmin_gt k hk hktop
    · have hk_ge_N0 : k ≥ N0 := by omega
      have hsup_k := hN0 k hk_ge_N0
      have hsup_ki : ((C : Int) + 1) * (k : Int) ≤ (a k : Int) := by
        have h1 : (((C + 1) * k : Nat) : Int) ≤ (a k : Int) := Int.ofNat_le.mpr hsup_k
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h1
        exact h1
      have hgk_ge : (k : Int) ≤ g k := by
        dsimp [g]
        have hmul : ((C + 1) * k : Int) = (C : Int) * (k : Int) + (k : Int) := by
          rw [Int.add_mul, Int.one_mul]
        rw [hmul] at hsup_ki
        omega
      have hgM_le : g M ≤ (a M : Int) := by
        dsimp [g]
        have hnonneg : (0 : Int) ≤ (C : Int) * (M : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
      have hk_gt_aM : (a M : Int) < (k : Int) := by omega
      omega
  refine ⟨n, hn_ge_M, ?_, ?_⟩
  · intro i hi_pos hi_lt
    have hle_left : g n ≤ g (n - i) := hmin_le (n - i) (by omega) (by omega)
    have hgt_right : g n < g (n + i) := hgt_all (n + i) (by omega)
    have hlin : (C : Int) * ((n + i : Nat) : Int) + (C : Int) * ((n - i : Nat) : Int) =
        2 * ((C : Int) * (n : Int)) := by
      have hsum_idx : ((n + i : Nat) : Int) + ((n - i : Nat) : Int) = 2 * (n : Int) := by omega
      calc
        (C : Int) * ((n + i : Nat) : Int) + (C : Int) * ((n - i : Nat) : Int)
            = (C : Int) * (((n + i : Nat) : Int) + ((n - i : Nat) : Int)) :=
              (Int.mul_add _ _ _).symm
        _ = (C : Int) * (2 * (n : Int)) := by rw [hsum_idx]
        _ = 2 * ((C : Int) * (n : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (C : Int) 2, Int.mul_assoc]
    dsimp [g] at hle_left hgt_right
    have hgt_right' : (a n : Int) - (C : Int) * (n : Int) <
        (a (n + i) : Int) - (C : Int) * ((n + i : Nat) : Int) := by
      rw [Int.natCast_add]
      exact hgt_right
    omega
  · have h1_margin : g M + 2 ≤ g 1 := hgM_margin 1 (by omega) (by omega)
    have hgt_end : g n < g (2 * n - 1) := hgt_all (2 * n - 1) (by omega)
    have hlin : (C : Int) * ((2 * n - 1 : Nat) : Int) + (C : Int) * (1 : Int) =
        2 * ((C : Int) * (n : Int)) := by
      have hsum_idx : ((2 * n - 1 : Nat) : Int) + 1 = 2 * (n : Int) := by omega
      calc
        (C : Int) * ((2 * n - 1 : Nat) : Int) + (C : Int) * (1 : Int)
            = (C : Int) * (((2 * n - 1 : Nat) : Int) + 1) := (Int.mul_add _ _ _).symm
        _ = (C : Int) * (2 * (n : Int)) := by rw [hsum_idx]
        _ = 2 * ((C : Int) * (n : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (C : Int) 2, Int.mul_assoc]
    dsimp [g] at h1_margin hgt_end hgn_le_gM
    omega

/-- Pomerance (1979) / Erdos #454 lower bound: for any superlinear sequence
`a : Nat -> Nat` with `a k` odd for all `k >= 2`, there are arbitrarily large `n`
such that `min_{0 < i < n} (a(n + i) + a(n - i)) >= 2 * a n + 2`. -/
theorem erdos454_limsup_ge_two (a : Nat → Nat)
    (hsuper : ∀ C : Nat, ∃ N : Nat, ∀ k : Nat, k ≥ N → C * k ≤ a k)
    (hodd : ∀ k : Nat, k ≥ 2 → a k % 2 = 1) :
    ∀ M : Nat, ∃ n : Nat, n ≥ M ∧
      ∀ i : Nat, 0 < i → i < n → 2 * a n + 2 ≤ a (n + i) + a (n - i) := by
  intro M
  let M' := max M 2
  obtain ⟨n, hn_ge, hstrict_all, hend⟩ := exists_supporting_hull_vertex a hsuper M' (by omega)
  have hge2 : ∀ i : Nat, 0 < i → i < n → 2 * a n + 2 ≤ a (n + i) + a (n - i) :=
    strict_hull_vertex_ge_two a n hodd (by omega)
      (fun i h1 h2 => hstrict_all i h1 (by omega)) hend
  exact ⟨n, by omega, hge2⟩
