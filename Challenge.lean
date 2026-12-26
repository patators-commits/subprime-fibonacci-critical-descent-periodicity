module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic

@[expose] public section

namespace Arxiv.«1207.5099»

def subprimePart (n : ℕ) : ℕ :=
  if n < 2 then n else if n.Prime then n else n / n.minFac

def step (state : ℕ × ℕ) : ℕ × ℕ :=
  (state.2, subprimePart (state.1 + state.2))

def EventuallyPeriodic (initial : ℕ × ℕ) : Prop :=
  ∃ preperiod period : ℕ, 0 < period ∧
    Function.IsPeriodicPt step period ((step^[preperiod]) initial)

def weight (x y : ℕ) : ℕ :=
  max (1070 * (x + y)) (900 * (x + 2 * y) + (x - y) + (y - x))

def Critical (x y : ℕ) : Prop :=
  let b := (x + y) / 2
  let m := y + b
  let c := subprimePart m
  let n := b + c
  let d := subprimePart n
  x % 2 = 1 ∧ y % 2 = 1 ∧ b % 2 = 0 ∧
    weight x y ≤ weight c d ∧
    (m.Prime ∨ n.Prime) ∧
    (m.Prime ∨ m.minFac ≤ 7) ∧
    (n.Prime ∨ n.minFac ≤ 7)

def DescentOrRepeat (x y : ℕ) : Prop :=
  ∃ j : ℕ,
    (∃ i < j, (step^[i]) (x, y) = (step^[j]) (x, y)) ∨
    (((step^[j]) (x, y)).1 % 2 = 1 ∧
     ((step^[j]) (x, y)).2 % 2 = 1 ∧
     weight ((step^[j]) (x, y)).1 ((step^[j]) (x, y)).2 < weight x y)

/-- Reduction to arbitrarily large critical odd pairs. -/
theorem conjecture_iff_critical_descent :
    (∀ x y : ℕ, 0 < x → 0 < y → EventuallyPeriodic (x, y)) ↔
    (∃ B : ℕ, ∀ x y : ℕ, B < x + y → Critical x y →
      DescentOrRepeat x y) := by
  sorry

end Arxiv.«1207.5099»
