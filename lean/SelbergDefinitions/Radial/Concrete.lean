module

public import SelbergDefinitions.Radial.Grid
public import SelbergDefinitions.Radial.Prime

@[expose] public section

noncomputable section
open Real Set

namespace Selberg.Radial
open Selberg.Interpolation

def valid (D : Levels) (Ps : ℝ) : Option (ℕ × ℕ × ℕ) → Prop
  | none => True
  | some (m, i, j) => D.Retained (Ps * 2 ^ m) i j

abbrev Idx (D : Levels) (Ps : ℝ) : Type := {o : Option (ℕ × ℕ × ℕ) // valid D Ps o}

def gcell (D : Levels) (Ps : ℝ) : Option (ℕ × ℕ × ℕ) → Cell
  | none => pcell D.k 0 Ps (Ps / 2) (Ps / 2)
  | some (m, i, j) => pcell D.k (D.left (Ps * 2 ^ m) i j)
      (D.left (Ps * 2 ^ m) i j + D.len (Ps * 2 ^ m) i) (D.left (Ps * 2 ^ m) i j)
      (D.len (Ps * 2 ^ m) i)

def gm (D : Levels) (Ps : ℝ) : Option (ℕ × ℕ × ℕ) → ℕ
  | none => ⌈D.c * (Ps / 2) / Real.log Ps⌉₊
  | some (m, i, _) => ⌈D.c * D.len (Ps * 2 ^ m) i / Real.log (Ps * 2 ^ m)⌉₊

def InitAdm (D : Levels) (Ps : ℝ) : Prop :=
  ∀ r < D.k, D.c * (Ps / 2) / Real.log Ps ≤ (Jset D.k (Ps / 2) (Ps / 2) r).card

def LevelAdm (D : Levels) (Ps : ℝ) : Prop :=
  ∀ m j, j < D.count (Ps * 2 ^ m) 0 → D.Admissible (Ps * 2 ^ m) 0 j

def cMM (k : ℕ) (d : ℝ) : ℝ :=
  Classical.epsilon (fun c : ℝ => 0 < c ∧ ∀ {d₀ Q a b a' Y : ℝ} {m : ℕ}, 0 < d₀ → 0 < Q → 0 ≤ a → a ≤ a' → 0 < Y →
      a' + Y ≤ b → 1 ≤ m → (∀ r < k, m ≤ (Jset k a' Y r).card) →
      (∀ x y : ℝ, a' ≤ x → x ≤ y → y ≤ a' + Y → Y / (3 * k) ≤ y - x →
        1 / (6 * k * d) * (rad d₀ Q b - rad d₀ Q a) ≤ rad d₀ Q y - rad d₀ Q x) →
      (pcell k a b a' Y).Good d₀ Q k (m * c))

variable {D : Levels} {Ps : ℝ}
variable {d Q : ℝ}
end Selberg.Radial
