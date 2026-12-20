module

public import SelbergDefinitions.Radial.Transform

@[expose] public section

noncomputable section
open Real Set Matrix

namespace Selberg.Radial

def third' (k : ℕ) (a Y : ℝ) (r : ℕ) : ℝ := a + r * Y / k + Y / (3 * k)

def Jset (k : ℕ) (a Y : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈third' k a Y r⌉₊ ⌈third' k a Y r + Y / (3 * k)⌉₊).filter Nat.Prime

def pcell (k : ℕ) (a b a' Y : ℝ) : Cell := ⟨a, b, (Finset.range k).biUnion (Jset k a' Y)⟩

end Selberg.Radial
