module

public import SelbergOrthogonality.Artin.ArtinSums

@[expose] public section

noncomputable section

namespace Selberg.Artin

def twLP {d : ℕ} (hd : 11 ≤ d) (L : ℕ) (τ : ℕ → ℝ) : LParam :=
  ⟨(artinTypes d hd).sat τ, archTwists d L⟩

theorem twLP_rep {d : ℕ} (hd : 11 ≤ d) (L : ℕ) {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) :
    (twLP hd L τ).RepProps d ∧ (twLP hd L τ).arch = archTwists d L ∧
      ∀ p : ℕ, p.Prime → ((twLP hd L τ).satake p).Nodup :=
  ⟨Automorphic.repProps_of ((artinTypes d hd).localUnitParams hτ), rfl,
    fun p _ => (artinTypes d hd).nodup_sat (hτ p)⟩

theorem twLP_sumAsymp {d : ℕ} (hd : 11 ≤ d) (L : ℕ) {τ τ' : ℕ → ℝ} (χ : PrimChar)
    (hτ' : ∀ p, |τ' p| < 1) (hs : Summable (fun p : Nat.Primes => |τ p| / (p : ℝ)))
    (hs' : Summable (fun p : Nat.Primes => |τ' p| / (p : ℝ))) :
    SumAsymp (twist (twLP hd L τ).finiteL χ) (twist (twLP hd L τ').finiteL χ) 1 loglog :=
  sumAsymp_Fc hd χ (fun p => (hτ' p).le) hs hs'

end Selberg.Artin
