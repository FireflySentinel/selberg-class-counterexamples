module

public import SelbergOrthogonality.Artin.Asymp
public import SelbergOrthogonality.Artin.NonVanish
public import SelbergOrthogonality.Artin.Product
public import SelbergOrthogonality.Artin.LocalArtin

@[expose] public section

noncomputable section

namespace Selberg.Artin

lemma bpow_one_eq {d : ℕ} (hd : 11 ≤ d) (p : ℕ) : (artinTypes d hd).bpow p 1 = (bt p : ℂ) := by
  apply Complex.ext
  · simp [Types.bpow, bt, artinTypes]
  · rw [Types.bpow_real]
    simp

theorem sumAsymp_Fc {d : ℕ} (hd : 11 ≤ d) {τ τ' : ℕ → ℝ} (χ : PrimChar)
    (hτ' : ∀ p, |τ' p| ≤ 1) (hs : Summable (fun p : Nat.Primes => |τ p| / p))
    (hs' : Summable (fun p : Nat.Primes => |τ' p| / p)) :
    SumAsymp (twist ((artinTypes d hd).Fc τ) χ) (twist ((artinTypes d hd).Fc τ') χ) 1 loglog :=
  sumAsymp_artin artinL_hH χ hτ' hs hs'
    (fun p hp => by rw [Types.Fc_prime _ τ hp, bpow_one_eq]; push_cast; ring)
    (fun p hp => by rw [Types.Fc_prime _ τ' hp, bpow_one_eq]; push_cast; ring)

end Selberg.Artin
