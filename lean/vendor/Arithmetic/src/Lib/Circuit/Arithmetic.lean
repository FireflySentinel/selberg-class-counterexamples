module

public import Lib.Circuit.Logic

@[expose] public section

namespace Circuit

variable {γ : Type} [HasCode γ] {ℓ s t : ℕ} {σ : GrowthScale} {a : γ → Fin (2 ^ t)}

namespace HasCircuitOfLevel

@[fun_prop] theorem testBit (ha : HasCircuitOfLevel ℓ σ s a) (i : ℕ) :
    HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i := by
  obtain low | high := lt_or_ge i t
  · exact ha.bit ⟨i, low⟩
  · exact (const false).congr fun x => Nat.testBit_lt_two_pow ((a x).2.trans_le (by gcongr))

theorem of_testBit (h : ∀ i < t, HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i)
    (short : t ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) a :=
  of_bits (fun p => h p.1 p.2) (by simpa)

theorem carry {i} (le : i ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 4)
    fun ((a, b) : Fin (2 ^ t) × Fin (2 ^ t)) => BitVec.carry i (.ofFin a) (.ofFin b) false := by
  let next (a b : Fin (2 ^ t)) (j) := Bool.atLeastTwo (a.1.testBit j) (b.1.testBit j)
  have value (i a b) : BitVec.carry i (.ofFin a) (.ofFin b) false =
      (List.range i).reverse.foldr (next a b) false := by
    induction i <;> simp_all [next, List.range_succ, BitVec.carry_succ]
  have step (j) : HasCircuitOfLevel ℓ σ (s + 3) fun ((a, b), c) => next a b j c :=
    (table fun ((u, v), c) => Bool.atLeastTwo u v c).comp
      (((id.fst.fst.testBit j).prodMk (id.fst.snd.testBit j)).prodMk id.snd)
  simp only [value]
  exact foldr step _ _ (by rw [List.length_reverse, List.length_range]; level)

@[fun_prop] theorem add (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 9) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 + z.2 := by
  refine of_testBit (fun i low => ?_) (by level)
  have parity : HasCircuitOfLevel ℓ σ s fun (u, v) => u ^^ v := table _
  have digit (a b : Fin (2 ^ t)) : (a + b).1.testBit i =
      (a.1.testBit i ^^ (b.1.testBit i ^^ BitVec.carry i (.ofFin a) (.ofFin b) false)) :=
    BitVec.getLsbD_add low (.ofFin a) (.ofFin b)
  simp only [digit]
  first_order [parity, carry (ℓ := ℓ) (t := t) (low.le.trans short)]

@[fun_prop] theorem lt (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 6) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 < z.2 := by
  have complement : HasCircuitOfLevel ℓ σ (s + 2) (Fin.rev : Fin (2 ^ t) → _) :=
    of_testBit (fun i low => ((table (!·)).comp (id.testBit i)).congr fun a => by
      simp [Nat.testBit_two_pow_sub_succ, low]) (by level)
  have lt_iff (a b : Fin (2 ^ t)) : a < b ↔ BitVec.carry t (.ofFin a.rev) (.ofFin b) false := by
    simp [BitVec.carry_width]
    omega
  simpa only [lt_iff] using
    (table (· = true)).comp ((carry short).comp ((complement.comp id.fst).prodMk id.snd))

@[fun_prop] theorem add_pi {J : Type} [Fintype J] (short : t ≤ σ s) (few : Fintype.card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 12) fun z : (J → Fin (2 ^ t)) × (J → Fin (2 ^ t)) => z.1 + z.2 := by
  simp only [Pi.add_def]
  first_order

theorem codeOrder_lt (short : size γ ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 7) fun z : γ × γ => (codeOrder γ).lt z.1 z.2 := by
  have number {r} : HasCircuitOfLevel ℓ σ r fun x : γ =>
      Fin.ofBits (Circuit.paddedCode (size γ) x) := paddedCode.copy (·, ()) (by simp [code])
  exact (lt short).comp ((number.comp id.fst).prodMk (number.comp id.snd))

end HasCircuitOfLevel

end Circuit
