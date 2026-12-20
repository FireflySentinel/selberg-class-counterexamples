module

public import New.Seed.Uncrossing.PlanarContraction
public import Lib.Circuit.Compile

@[expose] public section

open Finset Classical
open Fintype (card)

namespace PlaneNet

open Circuit

variable {D : Type} [Fintype D] {n q : ℕ} {F : List D → ℤ}

abbrev IsPlanarCount := IsPlanarContraction (D := D) {0, 1}

theorem IsPlanarCount.sum_append {p : ℕ} (h : IsPlanarCount n (q + p) (F ∘ .ofFn)) :
    IsPlanarCount (n + p) q ((fun x => ∑ s : Fin p → D, F (x ++ .ofFn s)) ∘ .ofFn) := by
  induction p generalizing q with
  | zero => simpa using h
  | succ p ih =>
    rw [show q + (p + 1) = q + 1 + p by omega] at h
    refine (ih h).step (j' := 0) (k := 0) (T := fun _ _ => 1) (by omega) (by simp) ?_
    simp +contextual [← (Fin.consEquiv fun _ => D).sum_comp, Fintype.sum_prod_type]

variable {ι : Type} {X L Z us : List ι} {Φ : (ι → D) → ℤ} {u v : ι}

variable (n us Φ) in

def IsPlanarCountOn : Prop :=
  ∃ F : List D → ℤ, IsPlanarCount n us.length (F ∘ .ofFn) ∧ ∀ η, Φ η = F (us.map η)

namespace IsPlanarCountOn

theorem test_pair (h : IsPlanarCountOn n (X ++ L ++ Z) Φ) (hL : L = [v] ∨ L = [v, u])
    (p : D → D → Prop) :
    IsPlanarCountOn (n + 1) (X ++ [u, v] ++ Z) fun η => if p (η u) (η v) then Φ η else 0 := by
  obtain ⟨F, count, value⟩ := h
  let T (m l : List D) : ℤ := if l = m.reverse.take L.length ∧ m.Pairwise p then 1 else 0
  let i := X.length
  let G (s : List D) := ∑ l : Fin L.length → D,
    T ((s.drop i).take 2) (.ofFn l) * F (s.take i ++ .ofFn l ++ (s.drop i).drop 2)
  have cut {x m z : List D} (hx : x.length = i) (hm : m.length = 2) :
      G (x ++ m ++ z) = ∑ l : Fin L.length → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z) := by
    simp [G, ← hx, ← hm, -List.drop_drop]
  refine ⟨G, ?_, fun η => ?_⟩
  ·
    rw [List.length_append, List.length_append] at count ⊢
    exact count.step (T := T) (by grind) (fun _ _ => by unfold T; split_ifs <;> simp)
      fun _ _ _ hx hm _ => cut hx hm
  ·
    have passes (l : Fin L.length → D) : T [η u, η v] (.ofFn l) =
        if l = η ∘ L.get ∧ p (η u) (η v) then 1 else 0 := by
      obtain rfl | rfl := hL <;> simp [T, funext_iff, Fin.forall_fin_succ]
    have old : .ofFn (η ∘ L.get) = L.map η := by rw [← List.map_ofFn, List.ofFn_get]
    rw [List.map_append, List.map_append, cut (by simp [i]) rfl]
    simp [passes, ite_and, old, value]

theorem insert_strand (h : IsPlanarCountOn n (X ++ Z) Φ) (ne : Z ≠ []) (u : ι)
    (r : ι → D → D → Prop) : IsPlanarCountOn (n + Z.length) (X ++ u :: Z)
      fun η => if ∀ v ∈ Z, r v (η u) (η v) then Φ η else 0 := by
  induction Z, ne using List.recNeNil generalizing X with
  | singleton v =>
    simpa using test_pair (u := u) (Z := []) (by simpa using h) (.inl rfl) (r v)
  | cons v Z _ ih =>
    have near := ih (X := X ++ [v]) (by simpa)
    rw [show X ++ [v] ++ u :: Z = X ++ [v, u] ++ Z by simp] at near
    simpa [← ite_and] using! near.test_pair (.inr rfl) (r v)

theorem forall_pairs (ne : us ≠ []) (r : ι → ι → D → D → Prop) : IsPlanarCountOn (us.length ^ 2) us
    fun η => if ∀ u ∈ us, ∀ v ∈ us, r u v (η u) (η v) then 1 else 0 := by
  induction us, ne using List.recNeNil with
  | singleton u =>
    exact ⟨fun s => if ∀ a ∈ s, r u u a a then 1 else 0, .single (by simp) (by grind), by simp⟩
  | cons u us ne grid =>
    obtain ⟨F, count, value⟩ :=
      insert_strand (X := []) grid ne u fun v a b => r u u a a ∧ r u v a b ∧ r v u b a
    exact ⟨F, count.mono (by simp; lia), by grind [List.head_mem ne]⟩

end IsPlanarCountOn

theorem isPlanarCount_of_pairs {W Y : Type} [Fintype W] [Fintype Y] (hq : 0 < q) {var : W → Y → D}
    (injective : Function.Injective fun y w => var w y) (glue : IsCheckedOnPairs var)
    (test : Fin q → W → D → D → Prop) :
    IsPlanarCount ((q + card W + 1) ^ 2) q fun x => #{y | ∀ i w, test i w (x i) (var w y)} := by
  let r : Fin q ⊕ W → Fin q ⊕ W → D → D → Prop
    | .inl i, .inr w => test i w
    | .inr v, .inr w => fun a b => ∃ y, a = var v y ∧ b = var w y
    | _, .inl _ => ⊤
  have solutions (x : Fin q → D) : #{y | ∀ i w, test i w (x i) (var w y)} =
      #{s : W → D | ∀ u v, r u v (u.elim x s) (v.elim x s)} := by
    refine card_bij (fun y _ w => var w y) ?solves (fun _ _ _ _ eq => injective eq) ?onto <;>
      simp only [mem_filter_univ]
    case solves => simpa +contextual [r] using fun y _ _ _ => ⟨y, rfl, rfl⟩
    case onto =>
      intro s solves
      obtain ⟨y, values⟩ := glue s fun v w => solves (.inr v) (.inr w)
      obtain rfl : s = (var · y) := funext values
      exact ⟨y, fun i w => solves (.inl i) (.inr w), rfl⟩
  let number := (Fintype.equivFin W).symm
  let us : List (Fin q ⊕ W) := .ofFn .inl ++ .ofFn (.inr ∘ number)
  obtain ⟨F, grid, tests⟩ := IsPlanarCountOn.forall_pairs (us := us) (by simp [us, hq.ne']) r
  rw [show us.length = q + card W by simp [us]] at grid
  convert grid.sum_append.mono (k := (q + card W + 1) ^ 2) (by lia) using 2 with x
  rw [solutions, natCast_card_filter]
  refine Fintype.sum_bijective _ number.bijective.comp_right _ _ fun s => ?_
  have all (u) : u ∈ us := by cases u <;> simp [us, ← number.eq_symm_apply]
  have values : us.map (Sum.elim x s) = .ofFn x ++ .ofFn (s ∘ number) := by
    simp [us, Function.comp_def]
  simpa [values, all] using tests (Sum.elim x s)

theorem isPlanarCount_of_hasCircuitOfLevel {Ω : Type} [HasCode Ω] {ℓ s : ℕ}
    {σ : GrowthScale} {shown : Ω → Bits q} {p : Ω → Prop} (hq : 0 < q)
    (h : HasCircuitOfLevel ℓ σ s fun ω => (shown ω, p ω)) :
    IsPlanarCount ((q + (size Ω + (q + 1) + σ s) + 1) ^ 2) q fun x : Fin q → Bits (ℓ + 8) =>
      #{ω | (fun i _ => shown ω i) = x ∧ p ω} := by
  obtain ⟨G, few, finds⟩ := h
  let A := BitIndex (Ω × Bits q × Prop) ⊕ {w ∈ G | ∀ i, Computes G fun ω => w ω i}
  let var : A → Ω → Bits (ℓ + 8)
    | .inl b => fun ω _ => code (ω, shown ω, p ω) b
    | .inr w => w
  have count : card A ≤ size Ω + (q + 1) + σ s := by
    grw [Fintype.card_sum, Fintype.card_coe, card_filter_le, few]
    simp
  let bit (b) : A := .inl (.inl b)
  let output (b) : A := .inl (.inr b)
  let test (i w) (a d : Bits (ℓ + 8)) :=
    (w = output (.inl (i, ())) → d = a) ∧ (w = output (.inr ()) → d 0)
  have passes (x ω) : (fun i _ => shown ω i) = x ∧ p ω ↔ ∀ i w, test i w (x i) (var w ω) := by
    have := Fin.pos_iff_nonempty.1 hq
    simp only [test, forall_and, forall_eq, forall_const]
    exact and_congr funext_iff decide_eq_true_iff.symm
  simp only [passes]
  convert (isPlanarCount_of_pairs hq ?injective ?glue test).mono (by grw [count])
  case injective =>
    exact fun ω ω' eq => code_injective (funext fun b => congr($eq (bit b) 0))
  case glue =>
    refine isCheckedOnPairs_of_computes (G := G) ?computed ?inputs ?gates
    case computed =>
      rintro ((b | b) | ⟨w, hw⟩) j
      · exact .input b
      · exact finds b
      · exact (mem_filter.1 hw).2 j
    case inputs => exact fun b => ⟨bit b, 0, fun _ => rfl⟩
    case gates => exact fun w mem reads => ⟨.inr ⟨w, mem_filter.2 ⟨mem, reads⟩⟩, rfl⟩

end PlaneNet
