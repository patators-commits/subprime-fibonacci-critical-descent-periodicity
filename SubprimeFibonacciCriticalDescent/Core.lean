module

public import SubprimeFibonacciCriticalDescent.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic

@[expose] public section

namespace Arxiv.«1207.5099»

lemma odd_spec {n : ℕ} (hn : 2 ≤ n) (ho : n % 2 = 1) :
    subprimePart n % 2 = 1 ∧
    subprimePart n ≤ n ∧
    (n.Prime ∨ 3 * subprimePart n ≤ n) ∧
    ((n.Prime ∨ n.minFac ≤ 7) ∨ 11 * subprimePart n ≤ n) := by
  by_cases hp : n.Prime
  · rw [subprimePart, if_neg (by omega), if_pos hp]
    exact ⟨ho, le_rfl, Or.inl hp, Or.inl (Or.inl hp)⟩
  have hm : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm2 := hm.two_le
  have he : n.minFac * subprimePart n = n := by
    rw [subprimePart, if_neg (by omega), if_neg hp]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have h3 : 3 ≤ n.minFac := by
    by_contra h
    have hd := Nat.minFac_dvd n
    rw [show n.minFac = 2 by omega] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hz : subprimePart n % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ subprimePart n := Nat.dvd_of_mod_eq_zero (by omega)
    have hd' : 2 ∣ n :=
      dvd_trans hd ⟨n.minFac, he.symm.trans (Nat.mul_comm _ _)⟩
    have := Nat.mod_eq_zero_of_dvd hd'
    omega
  have h3z : 3 * subprimePart n ≤ n :=
    le_trans (Nat.mul_le_mul_right _ h3) (le_of_eq he)
  refine ⟨hz, by omega, Or.inr h3z, ?_⟩
  by_cases h7 : n.minFac ≤ 7
  · exact Or.inl (Or.inr h7)
  have h11 : 11 ≤ n.minFac := by
    by_contra h
    have hc : n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10 := by omega
    rcases hc with hc | hc | hc <;> rw [hc] at hm <;> norm_num at hm
  exact Or.inr (le_trans (Nat.mul_le_mul_right _ h11) (le_of_eq he))

lemma half_descent {x y : ℕ}
    (h4 : 4 ≤ x + y) (he : (x + y) % 2 = 0)
    (hn : step (x, y) ≠ (x, y)) :
    subprimePart (x + y) = (x + y) / 2 ∧
    weight y ((x + y) / 2) < weight x y := by
  have hd : 2 ∣ x + y := Nat.dvd_of_mod_eq_zero he
  have hnp : ¬ (x + y).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hmin : (x + y).minFac = 2 := by
    have h₁ := (Nat.minFac_prime (show x + y ≠ 1 by omega)).two_le
    have h₂ := Nat.minFac_le_of_dvd (le_refl 2) hd
    omega
  have hsp : subprimePart (x + y) = (x + y) / 2 := by
    rw [subprimePart, if_neg (by omega), if_neg hnp, hmin]
  have hne : x ≠ y := by
    intro h
    apply hn
    change (y, subprimePart (x + y)) = (x, y)
    rw [hsp]
    exact Prod.ext h.symm (show (x + y) / 2 = y by omega)
  refine ⟨hsp, ?_⟩
  unfold weight
  omega

lemma block_descent {x y b c d : ℕ}
    (hx : 0 < x) (he : x + y = 2 * b)
    (hc : c ≤ y + b) (hd : d ≤ b + c)
    (h : 11 * c ≤ y + b ∨ 11 * d ≤ b + c ∨
      (3 * c ≤ y + b ∧ 3 * d ≤ b + c)) :
    weight c d < weight x y := by
  have hb : 0 < b := by omega
  have h₁ : 1070 * (x + y) ≤ weight x y := by
    unfold weight
    exact le_max_left _ _
  have h₂ : 900 * (x + 2 * y) ≤ weight x y := by
    unfold weight
    omega
  have hu : weight c d ≤ max (1070 * (c + d)) (901 * c + 1801 * d) := by
    unfold weight
    omega
  apply lt_of_le_of_lt hu
  rw [max_lt_iff]
  rcases h with h | h | ⟨h, h'⟩ <;> constructor <;> linarith

lemma least_weight (P : ℕ → ℕ → Prop) (h : ∃ x y, P x y) :
    ∃ x y, P x y ∧ ∀ u v, P u v → weight x y ≤ weight u v := by
  classical
  have hex : ∃ n : ℕ, ∃ x y, P x y ∧ weight x y = n := by
    obtain ⟨x, y, hp⟩ := h
    exact ⟨weight x y, x, y, hp, rfl⟩
  obtain ⟨x, y, hp, he⟩ := Nat.find_spec hex
  refine ⟨x, y, hp, ?_⟩
  intro u v huv
  rw [he]
  exact Nat.find_min' hex ⟨u, v, huv, rfl⟩

lemma critical_minimum (P : ℕ → ℕ → Prop)
    (hex : ∃ x y, P x y)
    (hf : ∀ x y, P x y → P y (subprimePart (x + y)))
    (hp : ∀ x y, P x y →
      0 < x ∧ 0 < y ∧ 4 ≤ x + y ∧ step (x, y) ≠ (x, y)) :
    ∃ x y, P x y ∧ Critical x y ∧
      ∀ u v, P u v → u % 2 = 1 → v % 2 = 1 →
        weight x y ≤ weight u v := by
  let Q : ℕ → ℕ → Prop := fun x y => P x y ∧ x % 2 = 1 ∧ y % 2 = 1
  have hQ : ∃ x y, Q x y := by
    obtain ⟨x, y, hxy, hmin⟩ := least_weight P hex
    obtain ⟨hx, hy, h4, hn⟩ := hp x y hxy
    have hnext := hf x y hxy
    by_cases he : (x + y) % 2 = 0
    · obtain ⟨hsp, hlt⟩ := half_descent h4 he hn
      rw [hsp] at hnext
      exact False.elim ((not_lt_of_ge (hmin _ _ hnext)) hlt)
    have ho : (x + y) % 2 = 1 := by omega
    obtain ⟨hz, -, -, -⟩ := odd_spec (by omega : 2 ≤ x + y) ho
    by_cases hyo : y % 2 = 1
    · exact ⟨y, subprimePart (x + y), hnext, hyo, hz⟩
    have hn' : 2 ≤ y + subprimePart (x + y) := by omega
    have ho' : (y + subprimePart (x + y)) % 2 = 1 := by omega
    have hz' := (odd_spec hn' ho').1
    exact ⟨_, _, hf _ _ hnext, hz, hz'⟩
  obtain ⟨x, y, ⟨hxy, hxo, hyo⟩, hmin⟩ := least_weight Q hQ
  obtain ⟨hx, hy, h4, hn⟩ := hp x y hxy
  have hev : (x + y) % 2 = 0 := by omega
  obtain ⟨hsp, hlt⟩ := half_descent h4 hev hn
  let b := (x + y) / 2
  have hb : x + y = 2 * b := by
    dsimp [b]
    omega
  have hpb : P y b := by
    have h := hf x y hxy
    rw [hsp] at h
    exact h
  have hbe : b % 2 = 0 := by
    by_contra h
    have hbo : b % 2 = 1 := by omega
    exact (not_lt_of_ge (hmin y b ⟨hpb, hyo, hbo⟩)) hlt
  let m := y + b
  let c := subprimePart m
  let n := b + c
  let d := subprimePart n
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmo : m % 2 = 1 := by dsimp [m]; omega
  obtain ⟨hco, hc, hc3, hc11⟩ := odd_spec hm2 hmo
  change c % 2 = 1 at hco
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hno : n % 2 = 1 := by dsimp [n]; omega
  obtain ⟨hdo, hd, hd3, hd11⟩ := odd_spec hn2 hno
  have hpc : P b c := hf _ _ hpb
  have hpd : P c d := hf _ _ hpc
  have hle : weight x y ≤ weight c d :=
    hmin c d ⟨hpd, hco, hdo⟩
  have hfall : ¬ (11 * c ≤ m ∨ 11 * d ≤ n ∨
      (3 * c ≤ m ∧ 3 * d ≤ n)) := by
    intro h
    exact (not_lt_of_ge hle) (block_descent hx hb hc hd h)
  have hprime : m.Prime ∨ n.Prime := by
    by_contra h
    have hm' : ¬ m.Prime := fun h' => h (Or.inl h')
    have hn' : ¬ n.Prime := fun h' => h (Or.inr h')
    exact hfall (Or.inr (Or.inr
      ⟨hc3.resolve_left hm', hd3.resolve_left hn'⟩))
  have hsmall₁ : m.Prime ∨ m.minFac ≤ 7 :=
    hc11.resolve_right (fun h => hfall (Or.inl h))
  have hsmall₂ : n.Prime ∨ n.minFac ≤ 7 :=
    hd11.resolve_right (fun h => hfall (Or.inr (Or.inl h)))
  exact ⟨x, y, hxy, ⟨hxo, hyo, hbe, hle, hprime, hsmall₁, hsmall₂⟩,
    fun u v huv hu hv => hmin u v ⟨huv, hu, hv⟩⟩

lemma escape_of_injective (f : ℕ → ℕ × ℕ)
    (hi : Function.Injective f) (B : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, B < (f k).1 + (f k).2 := by
  classical
  let g : Fin (B + 1) × Fin (B + 1) → ℕ :=
    fun p => Function.invFun f (p.1.val, p.2.val)
  refine ⟨Finset.univ.sup g + 1, ?_⟩
  intro k hk
  by_contra h
  let p : Fin (B + 1) × Fin (B + 1) :=
    (⟨(f k).1, by omega⟩, ⟨(f k).2, by omega⟩)
  have hg : g p = k := by
    change Function.invFun f (f k) = k
    exact Function.leftInverse_invFun hi k
  have hle : g p ≤ Finset.univ.sup g :=
    Finset.le_sup (f := g) (Finset.mem_univ p)
  omega

/-- Reduction to arbitrarily large critical odd pairs. -/
theorem conjecture_iff_critical_descent :
    (∀ x y : ℕ, 0 < x → 0 < y → EventuallyPeriodic (x, y)) ↔
    (∃ B : ℕ, ∀ x y : ℕ, B < x + y → Critical x y →
      DescentOrRepeat x y) := by
  constructor
  · intro hall
    refine ⟨0, ?_⟩
    intro x y _ hcrit
    have hx : x % 2 = 1 := hcrit.1
    have hy : y % 2 = 1 := hcrit.2.1
    obtain ⟨p, t, ht, hper⟩ := hall x y (by omega) (by omega)
    refine ⟨t + p, Or.inl ⟨p, by omega, ?_⟩⟩
    rw [Function.iterate_add_apply]
    exact Eq.symm (show (step^[t]) ((step^[p]) (x, y)) =
      (step^[p]) (x, y) from hper)
  · rintro ⟨B, hB⟩ x y hx hy
    by_contra hnon
    let f : ℕ → ℕ × ℕ := fun i => (step^[i]) (x, y)
    have hs : ∀ i, f (i + 1) = step (f i) := by
      intro i
      exact Function.iterate_succ_apply' step i (x, y)
    have hne : ∀ i j : ℕ, i < j → f i ≠ f j := by
      intro i j hij he
      apply hnon
      refine ⟨i, j - i, by omega, ?_⟩
      change (step^[j - i]) ((step^[i]) (x, y)) =
        (step^[i]) (x, y)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact he.symm
    have hinj : Function.Injective f := by
      intro i j he
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim (hne i j h he)
      · exact h
      · exact False.elim (hne j i h he.symm)
    have hpos : ∀ i, 0 < (f i).1 ∧ 0 < (f i).2 := by
      intro i
      induction i with
      | zero => exact ⟨hx, hy⟩
      | succ i ih =>
        rw [hs]
        refine ⟨ih.2, ?_⟩
        change 0 < subprimePart ((f i).1 + (f i).2)
        have ht : 2 ≤ (f i).1 + (f i).2 := by omega
        rw [subprimePart, if_neg (not_lt_of_ge ht)]
        split
        · omega
        · have hm := Nat.minFac_prime
            (show (f i).1 + (f i).2 ≠ 1 by omega)
          exact Nat.div_pos
            (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)) hm.pos
    obtain ⟨N, hN⟩ := escape_of_injective f hinj (B + 4)
    let P : ℕ → ℕ → Prop := fun u v => ∃ i, N ≤ i ∧ f i = (u, v)
    have hex : ∃ u v, P u v :=
      ⟨(f N).1, (f N).2, N, le_rfl, rfl⟩
    have hf : ∀ u v, P u v → P v (subprimePart (u + v)) := by
      rintro u v ⟨i, hi, he⟩
      refine ⟨i + 1, by omega, ?_⟩
      rw [hs, he]
      rfl
    have hp : ∀ u v, P u v →
        0 < u ∧ 0 < v ∧ 4 ≤ u + v ∧ step (u, v) ≠ (u, v) := by
      rintro u v ⟨i, hi, he⟩
      have h₁ := hpos i
      have h₂ := hN i hi
      have h₃ : step (f i) ≠ f i := by
        rw [← hs]
        exact (hne i (i + 1) (by omega)).symm
      rw [he] at h₁ h₂ h₃
      change B + 4 < u + v at h₂
      exact ⟨h₁.1, h₁.2, by omega, h₃⟩
    obtain ⟨a, b, ⟨i, hi, he⟩, hcrit, hmin⟩ :=
      critical_minimum P hex hf hp
    have hlarge := hN i hi
    rw [he] at hlarge
    change B + 4 < a + b at hlarge
    have hshift : ∀ t, f (t + i) = (step^[t]) (a, b) := by
      intro t
      change (step^[t + i]) (x, y) = (step^[t]) (a, b)
      rw [Function.iterate_add_apply]
      exact congrArg (step^[t]) he
    obtain ⟨j, hj⟩ := hB a b (by omega) hcrit
    rcases hj with ⟨l, hlj, heq⟩ | ⟨ho₁, ho₂, hlt⟩
    · have he' : f (l + i) = f (j + i) :=
        (hshift l).trans (heq.trans (hshift j).symm)
      have := hinj he'
      omega
    · let z := (step^[j]) (a, b)
      have hz : P z.1 z.2 := ⟨j + i, by omega, hshift j⟩
      exact (not_lt_of_ge (hmin z.1 z.2 hz ho₁ ho₂)) hlt

end Arxiv.«1207.5099»
