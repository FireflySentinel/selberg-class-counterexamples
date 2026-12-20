module

public import SelbergOrthogonality.Automorphic.Reduce.Lie
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

def Eb (e : Idx n) : Matrix (Fin n) (Fin n) ℝ := single e.1 e.2 (1 : ℝ)

theorem realSmooth_sum {ι : Type*} (s : Finset ι) {F : ι → Fn n}
    (hF : ∀ i ∈ s, RealSmooth (F i)) : RealSmooth (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realSmooth_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi => hF i (mem_insert_of_mem hi))

theorem lieDeriv_sum (X : Matrix (Fin n) (Fin n) ℝ) {ι : Type*} (s : Finset ι) {F : ι → Fn n}
    (hF : ∀ i ∈ s, RealSmooth (F i)) : lieDeriv X (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv X (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lieDeriv_zero X
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, lieDeriv_add (hF a (mem_insert_self a s)).lieSmooth
      (realSmooth_sum s fun i hi => hF i (mem_insert_of_mem hi)).lieSmooth,
      ih fun i hi => hF i (mem_insert_of_mem hi)]

theorem bword_smul (b : List (Idx n)) (c : ℂ) (f : Fn n) : bword b (c • f) = c • bword b f := by
  induction b with
  | nil => rfl
  | cons a b ih => rw [bword_cons, bword_cons, ih, lieDeriv_smul]

theorem bword_sum (b : List (Idx n)) {ι : Type*} (s : Finset ι) {F : ι → Fn n}
    (hF : ∀ i ∈ s, RealSmooth (F i)) : bword b (∑ i ∈ s, F i) = ∑ i ∈ s, bword b (F i) := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    rw [bword_cons, ih, lieDeriv_sum _ s fun i hi => realSmooth_bword (hF i hi) b]
    rfl

theorem bword_append (b b₀ : List (Idx n)) (f : Fn n) :
    bword (b ++ b₀) f = bword b (bword b₀ f) := by
  simp only [bword, List.foldr_append]

def wact (P : List (Idx n) →₀ ℂ) (f : Fn n) : Fn n := P.sum fun b c => c • bword b f

theorem act_eq (P : List (Idx n) →₀ ℂ) (f : Fn n) :
    wact P f = ∑ b ∈ P.support, P b • bword b f := rfl

theorem act_add (P Q : List (Idx n) →₀ ℂ) (f : Fn n) : wact (P + Q) f = wact P f + wact Q f :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem act_zero (f : Fn n) : wact 0 f = 0 := Finsupp.sum_zero_index

theorem act_finset_sum {ι : Type*} (s : Finset ι) (P : ι → List (Idx n) →₀ ℂ) (f : Fn n) :
    wact (∑ i ∈ s, P i) f = ∑ i ∈ s, wact (P i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, act_add, ih]

theorem act_single (b : List (Idx n)) (c : ℂ) (f : Fn n) :
    wact (Finsupp.single b c) f = c • bword b f :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem act_mapDomain (g : List (Idx n) → List (Idx n)) (P : List (Idx n) →₀ ℂ) (f : Fn n) :
    wact (P.mapDomain g) f = ∑ b ∈ P.support, P b • bword (g b) f :=
  Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem realSmooth_act (P : List (Idx n) →₀ ℂ) {f : Fn n} (hf : RealSmooth f) :
    RealSmooth (wact P f) :=
  realSmooth_sum _ fun b _ => (realSmooth_bword hf b).smul _

theorem lieDeriv_act (c : Idx n) (P : List (Idx n) →₀ ℂ) {f : Fn n} (hf : RealSmooth f) :
    lieDeriv (Eb c) (wact P f) = wact (P.mapDomain (c :: ·)) f := by
  rw [act_mapDomain, act_eq, lieDeriv_sum _ _ fun b _ => (realSmooth_bword hf b).smul _]
  refine sum_congr rfl fun b _ => ?_
  rw [lieDeriv_smul]
  rfl

theorem act_bword (b₀ : List (Idx n)) (P : List (Idx n) →₀ ℂ) (f : Fn n) :
    wact P (bword b₀ f) = wact (P.mapDomain (· ++ b₀)) f := by
  rw [act_mapDomain, act_eq]
  refine sum_congr rfl fun b _ => ?_
  rw [bword_append]

theorem lieDeriv_expand' {ψ : Fn n} (hψ : RealSmooth ψ) (X : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv X ψ = ∑ e : Idx n, ((X e.1 e.2 : ℝ) : ℂ) • bword [e] ψ := by
  funext g
  rw [lieDeriv_expand hψ, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rfl

def comm (c a : Idx n) : List (Idx n) →₀ ℂ :=
  ∑ e : Idx n, Finsupp.single [e] (((Eb c * Eb a - Eb a * Eb c) e.1 e.2 : ℝ) : ℂ)

theorem act_comm (c a : Idx n) {f : Fn n} (hf : RealSmooth f) :
    wact (comm c a) f = lieDeriv (Eb c * Eb a - Eb a * Eb c) f := by
  rw [comm, act_finset_sum, lieDeriv_expand' hf]
  refine sum_congr rfl fun e _ => ?_
  rw [act_single]

theorem lieDeriv_swap (c a : Idx n) {f : Fn n} (hf : RealSmooth f) :
    lieDeriv (Eb c) (lieDeriv (Eb a) f) = lieDeriv (Eb a) (lieDeriv (Eb c) f) + wact (comm c a) f := by
  rw [act_comm c a hf, ← lieDeriv_bracket hf]
  abel

def lapl (f : Fn n) : Fn n := ∑ e : Idx n, bword [e, e] f

theorem realSmooth_lapl {f : Fn n} (hf : RealSmooth f) : RealSmooth (lapl f) :=
  realSmooth_sum _ fun _ _ => realSmooth_bword hf _

def Rc (a : Idx n) : List (Idx n) →₀ ℂ :=
  ∑ c : Idx n, ((comm c a).mapDomain (c :: ·) + (comm c a).mapDomain (· ++ [c]))

theorem lapl_lieDeriv (a : Idx n) {g : Fn n} (hg : RealSmooth g) :
    lapl (lieDeriv (Eb a) g) = lieDeriv (Eb a) (lapl g) + wact (Rc a) g := by
  have h1 : ∀ c : Idx n, bword [c, c] (lieDeriv (Eb a) g) =
      bword [a, c, c] g + (wact ((comm c a).mapDomain (c :: ·)) g +
        wact ((comm c a).mapDomain (· ++ [c])) g) := by
    intro c
    rw [show bword [a, c, c] g = lieDeriv (Eb a) (lieDeriv (Eb c) (lieDeriv (Eb c) g)) from rfl]
    show lieDeriv (Eb c) (lieDeriv (Eb c) (lieDeriv (Eb a) g)) = _
    rw [lieDeriv_swap c a hg, lieDeriv_add ((hg.lieDerivSmooth _).lieDerivSmooth _).lieSmooth
      (realSmooth_act _ hg).lieSmooth, lieDeriv_act c _ hg,
      lieDeriv_swap c a (hg.lieDerivSmooth (Eb c))]
    have h3 : wact (comm c a) (lieDeriv (Eb c) g) = wact ((comm c a).mapDomain (· ++ [c])) g :=
      act_bword [c] _ g
    rw [h3]
    abel
  simp only [lapl]
  rw [sum_congr rfl fun c _ => h1 c, sum_add_distrib, lieDeriv_sum _ _ fun e _ =>
    realSmooth_bword hg _, Rc, act_finset_sum, sum_congr rfl fun c _ => act_add _ _ g]
  rfl

def wl : ℕ → Finset (List (Idx n))
  | 0 => {[]}
  | m + 1 => (univ ×ˢ wl m).image fun p => p.1 :: p.2

theorem mem_wl : ∀ (m : ℕ) (b : List (Idx n)), b ∈ wl m ↔ b.length = m
  | 0, b => by simp [wl, List.length_eq_zero_iff]
  | m + 1, b => by
    rw [wl, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have := (mem_wl m p.2).mp (mem_product.mp hp).2
      simp [this]
    · intro hb
      match b, hb with
      | c :: b', hb =>
        exact ⟨(c, b'), mem_product.mpr ⟨mem_univ _, (mem_wl m b').mpr (by simpa using hb)⟩, rfl⟩

theorem sum_wl_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (F : List (Idx n) → M) :
    ∑ b ∈ wl (m + 1), F b = ∑ c : Idx n, ∑ b ∈ wl m, F (c :: b) := by
  rw [wl, sum_image, sum_product]
  rintro ⟨c, b⟩ _ ⟨c', b'⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

theorem exists_comm_word : ∀ b : List (Idx n), ∃ P : List (Idx n) →₀ ℂ,
    (∀ b' ∈ P.support, b'.length = b.length + 1) ∧
      ∀ f : Fn n, RealSmooth f → lapl (bword b f) = bword b (lapl f) + wact P f
  | [] => ⟨0, by simp, fun f _ => by rw [act_zero, add_zero]; rfl⟩
  | a :: b₀ => by
    classical
    obtain ⟨P, hPl, hP⟩ := exists_comm_word b₀
    refine ⟨P.mapDomain (a :: ·) + (Rc a).mapDomain (· ++ b₀), ?_, fun f hf => ?_⟩
    · intro b' hb'
      rcases Finset.mem_union.mp (Finsupp.support_add hb') with h | h
      · obtain ⟨b'', hb'', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
        simp [hPl b'' hb'']
      · obtain ⟨b'', hb'', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
        have h2 : b''.length = 2 := by
          simp only [Rc] at hb''
          obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb'')
          rcases Finset.mem_union.mp (Finsupp.support_add hc) with h3 | h3 <;>
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h3)
            simp only [comm] at hw
            obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
            have := Finsupp.support_single_subset he
            simp only [Finset.mem_singleton] at this
            subst this
            simp
        simp [h2]
        omega
    · show lapl (lieDeriv (Eb a) (bword b₀ f)) = _
      rw [lapl_lieDeriv a (realSmooth_bword hf b₀), hP f hf,
        lieDeriv_add (realSmooth_bword (realSmooth_lapl hf) b₀).lieSmooth
          (realSmooth_act _ hf).lieSmooth, lieDeriv_act a _ hf, act_bword, act_add]
      show _ = lieDeriv (Eb a) (bword b₀ (lapl f)) + _
      abel

end Selberg.Automorphic.Reduce
