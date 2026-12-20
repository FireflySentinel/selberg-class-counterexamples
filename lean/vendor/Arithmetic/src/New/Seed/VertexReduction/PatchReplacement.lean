module

public import New.Seed.PlaneGraphs.PlanarityCertificate
public import New.Seed.VertexReduction.DegreeReduction
public import New.Seed.VertexReduction.PatchNetwork
public import New.Seed.Uncrossing.PatchLemma
public import Lib.Circuit.Cost

@[expose] public section

open Finset Circuit AddMonoidAlgebra
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight

variable {A D : Type} {c e n m t h N V X Y M ℓ : ℕ}

abbrev labelAsName {Λ A D L : Type} : Dart (Λ ⊕ A) × D × L → Dart (Λ ⊕ L) :=
  fun (d, _, l) => renameEdges (fun _ => l) d

abbrev EdgeCertificate (N : ℕ) := Bool → Fin N × Fin N

section
open VertexModel

open Classical in

theorem FormsDiscs.exists_certified [NeZero N]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ x m, 𝒮.IsConfiguration x m → 4 * m.card + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) {R : Type} [CommRing R] (entry : 𝒮.Site → R) :
    ∃ Valid : 𝒮.LabelledSite (EdgeCertificate N) Unit → Prop,
      FormsDiscs (fun u : Subtype Valid => u.1.letters.1.map labelAsName) ∧
      ∀ x, (𝒮.labelled _ Unit).partitionFunction (fun u => if Valid u then entry u.site else 0)
        (labelledLegs x) = 𝒮.partitionFunction entry x := by
  let read (d : Dart (EdgeCertificate N)) : ℕ × ℕ := (d.1 d.2).map (↑) (↑)
  let Valid (u : 𝒮.LabelledSite (EdgeCertificate N) Unit) :=
    PassesPlanarityTest read (u.letters.1.map labelAsName)
  refine ⟨Valid, formsDiscs_of_passes Subtype.prop, fun x => ?_⟩
  let Passes (K : Finset 𝒮.Site) (w : A → EdgeCertificate N) :=
    ∀ m ∈ K.1.map 𝒮.darts, PassesPlanarityTest (read ∘ Prod.map w id) m
  have certified (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ w, ∀ w', Passes K w' ↔
      AgreeOn (dartsOf (K.1.map 𝒮.darts)) (certifiedState (read ∘ Prod.map w' id))
        (certifiedState (read ∘ Prod.map w id)) := by
    obtain ⟨c, le, passes⟩ := discs.exists_passes_iff hK.closesInside
    have lt (d) : time (c d) < N := by
      grw [le, card_dartsOf_le (by simpa [darts]), small _ _ hK]
    let w (a) : EdgeCertificate N := fun b =>
      (⟨(c (a, b)).1, by grind⟩, ⟨(c (a, b)).2, by grind⟩)
    exact ⟨w, fun _ => passes _⟩
  choose! w passes using certified
  have valid_iff {K : Finset 𝒮.Site} (y : K → Unit) (w) :
      (∀ u ∈ univ.map (labelling deg y w), Valid u) ↔ Passes K w := by
    have renamed (s : K) : (labelling deg y w s).letters.1.map labelAsName =
        (𝒮.darts s).map (renameEdges w) := by simp [labelling, ShortList.map, darts]
    simp only [forall_mem_map, mem_univ, forall_const, Valid, renamed, passes_map, Passes,
      Multiset.forall_mem_map_iff]
    exact Subtype.forall
  have unique (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) (y' : K → Unit) (w')
      (valid : ∀ u ∈ univ.map (labelling deg y' w'), Valid u) :
      labelling deg y' w' = labelling deg default (w K) := by
    refine labelling_congr deg _ fun s a b mem => funext fun b' => ?_
    have states : read (w' a, b') = read (w K a, b') :=
      (passes K hK w').1 ((valid_iff ..).1 valid) (.inr a, b) (by simpa using ⟨s, s.2, mem⟩) b'
    exact Fin.val_injective.prodMap Fin.val_injective states
  have bij := discs.formsMaps.bijOn_labelling deg (Θ := (∀ u ∈ ·, Valid u))
    (fun K hK => (valid_iff ..).2 ((passes K hK _).2 fun _ _ _ => rfl)) unique
  calc _ = ∑ J : Finset _ with (𝒮.labelled _ Unit).IsConfiguration (labelledLegs x) J.1 ∧
          ∀ u ∈ J, Valid u, ∏ u ∈ J, entry u.site := by
        simp only [partitionFunction, prod_ite_zero, ← sum_filter, filter_filter]
    _ = 𝒮.partitionFunction entry x := .symm <| bij.sum_filter_eq fun K _ => by
        rw [prod_map, ← prod_coe_sort K]
        rfl

theorem card_labelledSite_le {L : Type} [Fintype L] (𝒮 : VertexModel (Fin (e + 1) ⊕ A) D) :
    card (𝒮.LabelledSite L Unit) ≤ card 𝒮.Site * (card L + 1) ^ 4 :=
  calc _ ≤ card (𝒮.Site × ShortList L) :=
        Fintype.card_le_of_injective (fun u => (u.site, u.letters.map (·.2.2))) fun _ _ eq =>
          LabelledSite.eq_of_labels_eq (congrArg Prod.fst eq) rfl (congrArg Prod.snd eq)
    _ ≤ _ := by grw [Fintype.card_prod, card_subtype_length_le]

theorem FormsDiscs.exists_discModel_of_card_le [NeZero N] [Fintype A] [Fintype D]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ x m, 𝒮.IsConfiguration x m → 4 * m.card + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (names : e + 1 + N ^ 4 ≤ 2 ^ t)
    (data : (card A + 1) * (card D * N ^ 4) ≤ 2 ^ (t ^ 4 + 1))
    (sites : card 𝒮.Site * (N ^ 4 + 1) ^ 4 ≤ 2 ^ (t ^ 4 / 4))
    {a : 𝒮.Site → ℤ} (ha : ∀ s, a s ∈ ({0, 1} : Set ℤ)) {σ : 𝒮.Site → Exponent (c + 2)}
    (abs_le : ∀ s i, |σ s i| ≤ (2 ^ t : ℕ))
    (paid : ∀ s, (2 * t ^ 4 : ℕ) ≤ σ s 0 + σ s 1) (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e t c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction (fun s => a s • term (σ s)) (bit ∘ x) := by
  classical
  let L := EdgeCertificate N
  have labels : card L = N ^ 4 := by simp [L, ← sq, ← pow_mul]
  let entry (s) := a s • term (σ s)
  obtain ⟨Valid, certified, value_eq⟩ := discs.exists_certified small deg entry
  let 𝒯 := 𝒮.labelled L Unit
  obtain ⟨write, bit_eq⟩ : ∃ write : Option A × D × L ↪ Bits (t ^ 4 + 1),
      ∀ b, write (none, bit b, Classical.arbitrary L) = constantString b := by
    obtain ⟨f⟩ : Nonempty (Option A × D × L ↪ Bits (t ^ 4 + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [labels])
    let old (b) := f (none, bit b, Classical.arbitrary L)
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm _, ∀ b, π (old b) = constantString b :=
      Equiv.Perm.exists_extending_pair old _ (fun _ => by simp [old]) constantString.injective
    exact ⟨f.trans π.toEmbedding, hπ⟩
  let f := fun ((d, a) : Dart (Fin (e + 1) ⊕ A) × D × L) =>
    (labelAsName (d, a), write (d.1.getRight?, a))
  have injective : f.Injective := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> simp +contextual [f, labelAsName]
  let 𝒰 : VertexModel _ _ :=
    { Site := {s : 𝒯.Site // Valid s ∧ a s.site = 1}
      lettersAt s := (𝒯.lettersAt s).map f }
  let 𝒟 : DiscModel e t c :=
    { Name := L, vertexModel := 𝒰
      card_edge := by rwa [labels]
      card_site := by grw [Fintype.card_subtype_le, card_labelledSite_le, labels, sites]
      formsDiscs := certified.comp (.map id fun _ => And.left) fun _ => List.map_map
      length_le s := by simpa [𝒰, 𝒯] using s.1.letters.length_le
      exponent s := σ s.1.site
      abs_le _ := abs_le _
      cost_le _ := mod_cast paid _ }
  let entry' (u : 𝒯.Site) := if Valid u then entry u.site else 0
  have same (s : 𝒰.Site) : 𝒟.table s = entry' s.1 := by simp [𝒟, entry', entry, s.2]
  have kept (u) (ne : entry' u ≠ 0) : Valid u ∧ a u.site = 1 :=
    (ite_ne_right_iff.1 ne).imp_right fun ne => (ha _).resolve_left (left_ne_zero_of_smul ne)
  refine ⟨𝒟, fun x => ?_⟩
  calc 𝒟.value x
    _ = 𝒯.partitionFunction entry' (labelledLegs (bit ∘ x)) :=
        discs.formsMaps.labelled.partitionFunction_eq_of_injective Subtype.val injective
          (comm := fun _ => rfl) (legs := by simp [f, labelAsName, labelledLegs, bit_eq])
          (letters := fun _ => rfl) Subtype.val_injective same
          (dropped := fun _ _ u _ ne => ⟨⟨u, kept u ne⟩, rfl⟩)
    _ = 𝒮.partitionFunction entry (bit ∘ x) := value_eq _

end

section Contractions
variable [Fintype D]

open Classical in

theorem Exponent.exists_sum_eq {U : Type} [Fintype U] [Nonempty U] {τ : Exponent (c + 2)}
    (paid : h * card U ≤ τ 0 + τ 1) (bounded : ∀ i, |τ i| ≤ Y) :
    ∃ σ : U → Exponent (c + 2), ∑ u, σ u = τ ∧ ∀ u, (∀ i, |σ u i| ≤ 2 * Y) ∧ h ≤ σ u 0 + σ u 1 := by
  let u₀ := Classical.arbitrary U
  refine ⟨fun u => Pi.single 1 ↑h + if u = u₀ then τ - Pi.single 1 (card U * h : ℤ) else 0, ?_,
    fun u => ?_⟩
  · simp [sum_add_distrib, ← Pi.single_smul']
  · have one : h ≤ h * card U := Nat.le_mul_of_pos_right h Fintype.card_pos
    simp only [Pi.add_apply, ite_apply, Pi.sub_apply, Pi.zero_apply]
    grind [bounded 0, bounded 1, show (0 : Fin (c + 2)) ≠ 1 from Fin.zero_ne_one]

variable (h N V Y) in

def IsSumOfPlanarTerms (F : (Fin ℓ → D) → Weight (c + 2)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → (Fin ℓ → D) → ℤ) (τ : J → Exponent (c + 2)),
    card J ≤ 2 ^ N ∧
      (∀ ν, ∃ i ≤ V, IsPlanarCount i ℓ (g ν) ∧ h * i ≤ τ ν 0 + τ ν 1 ∧ ∀ j, |τ ν j| ≤ Y) ∧
      ∀ δ, F δ = ∑ ν, g ν δ • term (τ ν)

open VertexModel in

theorem FormsDiscs.exists_discModel [Fintype A] (ht : 8 ≤ t) (hD : card D ≤ 2 ^ (3 * t ^ 4))
    {H : Type} [Fintype H] {shape : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs shape)
    {F : (ofShapes D shape).Site → Weight (c + 2)}
    (draws : ∀ p, IsSumOfPlanarTerms (2 * (16 * t) ^ 4) (120 * t ^ 4) (2 ^ t) (2 ^ (15 * t))
      (F ⟨p, ·⟩))
    (shapes : card H ≤ 2 ^ t ^ 4) (edges : e + 1 + card A ≤ 2 ^ t) (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = (ofShapes D shape).partitionFunction F (bit ∘ x) := by
  classical
  have := Nonempty.intro (bit true)
  choose T _ g τ (summands : ∀ p, card (T p) ≤ 2 ^ (120 * t ^ 4)) drawn sum_eq using draws
  choose i i_le counts cost bounded using fun ν : Sigma T => drawn ν.1 ν.2
  choose Γ table vertices_le mem count_eq using counts
  have paid (ν) : (2 * (16 * t) ^ 4 : ℕ) * card (Γ ν).Vertex ≤ τ ν.1 ν.2 0 + τ ν.1 ν.2 1 := by
    grw [vertices_le, cost]
  have card_le (ν) : card (Γ ν).Vertex ≤ 2 ^ t := (vertices_le ν).trans (i_le ν)
  have terms : card (Sigma T) ≤ 2 ^ (121 * t ^ 4) :=
    (Fintype.card_sigma_le summands).trans (by log_bound)
  choose σ total abs_le shares using fun ν => Exponent.exists_sum_eq (paid ν) (bounded ν)
  have room : 2 * 2 ^ (15 * t) ≤ 2 ^ (16 * t) := by log_bound
  let weighted (ν v l) := table ν v l • term (σ ν v)
  have value (ν : Sigma T) (δ) :
      (Γ ν).signature (weighted ν) δ = g ν.1 ν.2 δ • term (τ ν.1 ν.2) := by
    rw [PlaneGraph.signature_smul, prod_term, total, count_eq]
  have copies : FormsDiscs fun ν : Sigma T => shape ν.1 := discs.comp _ fun _ => rfl
  let 𝒮 := ofShapes D (PlaneNet.substitute Γ)
  let entry (s : 𝒮.Site) := weighted s.1.1 s.1.2 (.ofFn s.2)
  have plane : FormsDiscs 𝒮.darts := (copies.substitute Γ).ofShapes
  have legs : e + 1 ≤ 2 ^ t := le_of_add_le_left edges
  have old_names : card A ≤ 2 ^ t := le_of_add_le_right edges
  have short : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  let N := 2 ^ (2 * t + 7)
  have old : card (Dart (Fin (e + 1) ⊕ A)) ≤ 2 ^ (t + 1) := by simpa [pow_succ]
  have few (x m) (hm : 𝒮.IsConfiguration x m) : 4 * m.card + (e + 1) + 1 ≤ N := by
    have closes : ClosesInside ((m.map (·.1)).map (PlaneNet.substitute Γ)) := by
      simpa [𝒮] using hm.closesInside
    grw [← m.card_map (·.1), copies.card_le_of_substitute Γ card_le closes]
    log_bound
  have names : e + 1 + N ^ 4 ≤ 2 ^ (16 * t) := by log_bound
  have card_edge (ν) : card (Γ ν).Edge ≤ 2 * 2 ^ t := by grw [(Γ ν).card_edge_le, card_le]
  have data : (card (A ⊕ Σ ν, (Γ ν).Edge) + 1) * (card D * N ^ 4) ≤ 2 ^ ((16 * t) ^ 4 + 1) := by
    grw [Fintype.card_sum, Fintype.card_sigma_le card_edge]
    log_bound
  have fillings (v) : card (Fin (PlaneNet.substitute Γ v).length → D) ≤ card D ^ 4 := by
    grw [Fintype.card_pi_const, List.length_map, PlaneGraph.length_le]
  have sites : card 𝒮.Site * (N ^ 4 + 1) ^ 4 ≤ 2 ^ ((16 * t) ^ 4 / 4) := by
    grw [Fintype.card_sigma_le fillings, Fintype.card_sigma_le card_le]
    log_bound
  have deg (s) : (𝒮.lettersAt s).length ≤ 4 := by simp [𝒮, PlaneGraph.length_le]
  obtain ⟨𝒟, value_eq⟩ : ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction entry (bit ∘ x) :=
    plane.exists_discModel_of_card_le few deg names data sites (fun _ => mem ..)
      (σ := fun s => σ s.1.1 s.1.2) (fun _ j => (abs_le _ _ j).trans (mod_cast room))
      (fun _ => shares _ _) bit
  refine ⟨𝒟, fun x => (value_eq x).trans ?_⟩
  simpa only [value, ← sum_eq] using discs.partitionFunction_substitute weighted (bit ∘ x)

theorem IsPlanarCount.exists_isSumOfPlanarTerms {f : (Fin ℓ → D) → ℤ} {b N' : ℕ}
    (grid : IsPlanarCount M ℓ f) (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M ℓ (μ * f ·))
    (hb : h * M < b) (few : b * 2 ^ (N + 4) ≤ 2 ^ N') {τ : Exponent (c + 1)}
    (hτ : ∀ i, |τ i| ≤ X) (hY : X + b + h * ℓ ≤ Y) (hV : M + ℓ ≤ V) :
    ∃ F, IsSumOfPlanarTerms h N' V Y F ∧
      ∀ δ, forget (F δ) ∈ twoAdic ∧ forget (forget (F δ)) = f δ • portTerm (h * ℓ) τ := by
  obtain ⟨z, digits, f_eq⟩ := grid.exists_digits hb.pos sums
  choose J _ e g card_le kinds sum_eq using fun j : Fin b => digits j j.2
  let credit (j : ℕ) : Exponent (c + 3) := vecCons (h * ℓ - (τ 0 - j)) (vecCons ↑(h * ℓ) τ)
  let σ (ν : Sigma J) : Exponent (c + 4) := vecCons (τ 0 - ν.1 + b - e ν.1 ν.2) (credit ν.1)
  have total (δ) : forget (∑ ν : Sigma J, g ν.1 ν.2 δ • term (σ ν)) =
      ∑ j ∈ range b, z j δ • dyadic (τ 0 - j) (credit j) :=
    calc _ = ∑ j, (∑ ν, (-2) ^ e j ν * g j ν δ) • dyadic (τ 0 - j + b) (credit j) := by
          simp [σ, Fintype.sum_sigma, sum_smul, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]
      _ = _ := by
          simp [← Int.modEq_zero_iff.1 (sum_eq _ δ), neg_two_pow_mul_smul_dyadic, sum_range,
            -zsmul_eq_mul]
  refine ⟨_, ⟨Sigma J, inferInstance, fun ν => g ν.1 ν.2, σ, ?_, ?_, fun _ => rfl⟩,
    fun δ => ⟨?_, ?_⟩⟩
  · grw [Fintype.card_sigma_le card_le, Fintype.card_fin, few]
  ·
    rintro ⟨j, ν⟩
    have paid : σ ⟨j, ν⟩ 0 + σ ⟨j, ν⟩ 1 = h * ℓ + (b - e j ν) := by
      simp [σ, credit]
      ring
    have small (low : e j ν ≤ b) : ∀ i, |σ ⟨j, ν⟩ i| ≤ Y := by
      simp only [σ, credit, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      grind [hτ 0]
    obtain ⟨low, main⟩ | ⟨low, error⟩ := kinds j ν
    · exact ⟨ℓ, by lia, main, by lia, small low.le⟩
    · exact ⟨M, by lia, error, by lia, small (by lia)⟩
  ·
    rw [total]
    refine sum_mem fun j _ => zsmul_mem (S := Subring _) (Subring.subset_closure ?_) _
    exact ⟨credit j, by simp [credit]⟩
  ·
    rw [total, f_eq]
    simp [credit, sum_smul, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]

end Contractions

open VertexModel

variable {g : ℕ} (𝒟 : DiscModel e t c)

local notation "B" => massBound g

open Classical in

theorem DiscModel.card_endLabels_and_patch_le (hc : c < t)
    (large : 32 * (B + 1) * (192 * g + 1) ≤ t) :
    card (EndLabels 𝒟.VertexName g) ≤ 2 ^ t ^ 4 ∧ card (Patch g 𝒟.vertexName) ≤ 2 ^ t ^ 4 := by
  let Λ := Fin (e + 1)
  let N := 𝒟.VertexName
  have ht : 32 ≤ t := by lia
  have darts : card (Dart (Λ ⊕ 𝒟.Name)) ≤ 2 ^ (t + 1) := by simpa [Λ, pow_succ] using 𝒟.card_edge
  have bits : (t + 2) * (t + 5) ≤ t ^ 3 := by nlinarith [Nat.mul_le_mul_right (t * t) ht]
  have values : 2 * 2 ^ t + 1 ≤ 2 ^ (t + 2) := by grind
  have exponents : c + 2 ≤ t + 1 := by lia
  have names : card N ≤ 2 ^ t ^ 3 := by
    grw [Fintype.card_prod, card_subtype_length_le, Fintype.card_coe, Exponent.card_Icc, exponents]
    log_bound
  let u := (192 * g + 1) * t ^ 3
  have room : 32 * (B + 1) * u ≤ t ^ 4 := by grw [← mul_assoc, large, ← pow_succ']
  have labels : card (VertexLabel N g) ≤ 2 ^ u := by
    rw [Fintype.card_pi_const]
    log_bound
  have ends : card (EndLabels N g) ≤ 2 ^ (2 * u) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    log_bound
  have long : t + 2 ≤ u := by lia
  have members : card (LabelledVertex Λ 𝒟.Name N g) + 1 ≤ 2 ^ (32 * u) := by
    grw [Fintype.card_prod, card_subtype_length_le, Fintype.card_prod (Dart _)]
    log_bound
  have short (P : Patch g 𝒟.vertexName) : P.vertices.toList.length ≤ B := by simpa using P.card_le
  refine ⟨by log_bound, ?_⟩
  calc _ ≤ card {l : List (LabelledVertex Λ 𝒟.Name N g) // l.length ≤ B} :=
        Fintype.card_le_of_injective (fun P => ⟨_, short P⟩) fun P P' same => Patch.ext <| by
          rw [← toList_toFinset P.vertices, Subtype.mk.inj same, toList_toFinset]
    _ ≤ _ := by
        grw [card_subtype_length_le, members]
        log_bound

variable (g) in

theorem DiscModel.eventually_exists_rewrite {K : Type} [Field K] [NumberField K]
    (tree : ¬Tensor.HasNonTreeFunctional K) : ∀ᶠ t in Filter.atTop,
      ∀ {c e : ℕ} (𝒟 : DiscModel e t c), c < t → ∃ 𝒟' : DiscModel e (16 * t) (c + 3), ∀ x,
        forget (𝒟'.value x) ∈ twoAdic ∧
          forget (forget (𝒟'.value x)) = 𝒟.patchValue g (2 * (16 * t) ^ 4) x := by
  classical
  let M := (2 * (B + B ^ 2) + 1) ^ 2
  let C := 2 * 16 ^ 4 * (M + 1)
  filter_upwards [(Filter.tendsto_pow_atTop four_ne_zero).eventually
    (eventually_isSumOfPlanarCounts tree (B + B ^ 2) C),
    Filter.eventually_ge_atTop (32 * (B + 1) * (192 * g + 1))] with t splits large c e 𝒟 hc
  let n := t ^ 4
  have mass : 32 * (B + 1) ≤ t := by lia
  have short : t ≤ n := Nat.le_self_pow four_ne_zero t
  obtain ⟨ends, few⟩ : card (EndLabels 𝒟.VertexName g) ≤ 2 ^ n ∧
      card (Patch g 𝒟.vertexName) ≤ 2 ^ n := 𝒟.card_endLabels_and_patch_le hc large
  let D := Bits (n + 1) × EndLabels 𝒟.VertexName g
  have wide : 2 ^ n ≤ card D :=
    .trans (by simp [pow_succ]) (Fintype.card_le_of_surjective _ Prod.fst_surjective)
  have data : card D ≤ 2 ^ (3 * n) := by
    grw [Fintype.card_prod, ends, Fintype.card_pi_const, Fintype.card_bool]
    log_bound
  let h := 2 * (16 * t) ^ 4
  let b := C * n
  have pays : h * M < b := by grind
  have few_terms : b * 2 ^ (100 * n + 4) ≤ 2 ^ (120 * n) := by log_bound
  let bit : Bool ↪ D := constantString.trans (.sectL _ (Classical.arbitrary _))
  let τ (P : Patch g 𝒟.vertexName) : Exponent (c + 2) := ∑ v ∈ P.vertices, (v.1 0).2
  let f (P : Patch g 𝒟.vertexName) (δ : _ → D) : ℤ := card (PatchConfiguration P δ)
  suffices ∀ P, ∃ F, IsSumOfPlanarTerms h (120 * n) (2 ^ t) (2 ^ (15 * t)) F ∧ ∀ δ,
      forget (F δ) ∈ twoAdic ∧
        forget (forget (F δ)) = f P δ • portTerm (h * P.ports.length) (τ P) by
    choose F drawn counted forget_eq using this
    obtain ⟨𝒟', value_eq⟩ : ∃ 𝒟' : DiscModel e (16 * t) (c + 3), ∀ x, 𝒟'.value x =
        (ofShapes D Patch.ports).partitionFunction (fun r => F r.1 r.2) (bit ∘ x) :=
      (formsDiscs_ports 𝒟.formsDiscs).exists_discModel (by omega) data drawn few 𝒟.card_edge bit
    refine ⟨𝒟', fun x => ?_⟩
    simp only [value_eq, patchValue, partitionFunction, map_sum, map_prod, forget_eq]
    exact ⟨sum_mem fun _ _ => prod_mem fun _ _ => counted _ _, rfl⟩
  intro P
  let ℓ := P.ports.length
  have ports : 0 < ℓ := List.length_pos_iff.2 ((formsDiscs_ports 𝒟.formsDiscs).ne_nil P)
  have bounded (i) : |τ P i| ≤ (B * 2 ^ t : ℕ) := by
    simp only [τ, Finset.sum_apply]
    grw [abs_sum_le_sum_abs, Exponent.mem_Icc.1 (Subtype.prop _), sum_const, P.card_le]
    simp
  have network : IsSmallNetwork (B + B ^ 2) n ℓ (f P) := P.isSmallNetwork 𝒟.card_site ports
  have grid : IsPlanarCount M ℓ (f P) := network.isPlanarCount wide
  have sums (μ) : IsSumOfPlanarCounts (2 ^ b) b (100 * n) M ℓ (μ * f P ·) :=
    splits D ⟨wide, data⟩ ℓ _ network b le_rfl μ
  have few_ports : ℓ ≤ B := P.length_le
  have exponents : B * 2 ^ t + b + h * ℓ ≤ 2 ^ (15 * t) := by log_bound
  have vertices : M + ℓ ≤ 2 ^ t := by log_bound
  exact grid.exists_isSumOfPlanarTerms sums pays few_terms bounded exponents vertices

end PlaneNet
