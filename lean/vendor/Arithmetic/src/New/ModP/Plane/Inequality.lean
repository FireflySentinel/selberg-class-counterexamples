module

public import New.ModP.ParabolicBundle.HNFiltration.Frobenius
public import New.ModP.Plane.Polynomials

@[expose] public section

open Function ParabolicBundle ValuedModule RankModule RealFiltration Filter Topology
  CatZeroCone Fintype MetricLattice Matrix OnePoint

namespace ModP.Plane

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι Λ : Type} [Fintype ι] [Fintype Λ]
  {n q R : ℕ}

local notation "K" => 𝔽̄_[p]

variable (n R) in

noncomputable def conditionCount (z : M.Filtration) : ℝ :=
  ∑ j ∈ .range (n + 1), (n + 1 - j : ℕ) * (1 - dim (z.step (R - j)))

theorem eventually_two_mul_conditionCount {z : M.Filtration} (hz : z.HasIntegerJumps R) :
    ∀ᶠ n in atTop, 2 * conditionCount n R z =
      (2 * n + 3) * (R - z.mean) - (‖z‖ ^ 2 + R * (R - 2 * z.mean)) := by
  filter_upwards [eventually_ge_atTop (2 * R)] with n large
  obtain ⟨S, le, eq⟩ : ∃ S ≥ R, n + 1 = R + S := ⟨n + 1 - R, by omega⟩
  have bounds : z ∈ Set.Icc (const (-S)) (const R) := ⟨(hz.mono le).isBounded.1, hz.isBounded.2⟩
  let c (j : ℕ) := 1 - dim (z.step (R - j))
  have mean_eq : ∑ j ∈ .range (n + 1), c j = R - z.mean := by
    simp [c, eq, mean, lovasz_eq_sum_of_mem_Icc hz.step_ceil bounds dim_bot, dim_top]
    ring
  have norm_eq : ∑ j ∈ .range (n + 1), (2 * (R - j) - 1) * c j = R ^ 2 - ‖z‖ ^ 2 := by
    simp only [c, mul_one_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_range_two_mul_sub_sub_one, eq,
      norm_sq_eq_sum hz.step_ceil bounds]
    simp [dim_top]
    ring
  calc _ = (2 * n + 3 - 2 * R) * (R - z.mean) + (R ^ 2 - ‖z‖ ^ 2) := by
        simp only [← mean_eq, ← norm_eq, conditionCount, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j early => ?_
        simp [c, show j ≤ n + 1 by grind]
        ring
    _ = _ := by ring

variable (n R) in

noncomputable def saving (z : ι → M.Filtration) (h : M.Filtration) : ℝ :=
  ∑ v, conditionCount n R (z v) - conditionCount n (∑ _ : ι, R) h

theorem eventually_two_mul_saving {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) {h : M.Filtration} (hh : h.HasIntegerJumps (∑ _ : ι, R))
    (mean : h.mean = ∑ v, (z v).mean) : ∀ᶠ n in atTop, 2 * saving n R z h =
      ‖h‖ ^ 2 - ∑ v, ‖z v‖ ^ 2 + (card ι - 1) * ∑ v, R * (R - 2 * (z v).mean) := by
  filter_upwards [eventually_all.2 fun v => eventually_two_mul_conditionCount (hz v),
    eventually_two_mul_conditionCount hh] with n members total
  rw [saving, mul_sub, Finset.mul_sum, total, mean]
  simp [members, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sum_codim_eq_conditionCount (ν : ι ↪ OnePoint K) (s : OnePoint K) {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) :
    ∑ d : Fin (q + 1), relVal ⊤ (parabolicSections ν z (fun _ => R) (d + 1)) =
      conditionCount q (∑ _ : ι, R) ((hnFiltration ν z).fibre s) := by
  let a (j : ℕ) := dim (((hnFiltration ν z).fibre s).step ((∑ _ : ι, R : ℕ) - j))
  have sections (e) : dim (parabolicSections ν z (fun _ => R) e) = ∑ j ∈ .range e, a j := by
    simp only [a, fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s hz,
      dim_parabolicSections_eq_sum hz s]
  calc _ = ∑ d ∈ .range (q + 1), ∑ j ∈ .range (d + 1), (1 - a j) := by
        simp [relVal, dim_top, sections, Finset.sum_range _ (n := q + 1)]
    _ = _ := by
        rw [Finset.sum_range_diag_flip _ fun j _ => 1 - a j]
        simp only [conditionCount, Finset.sum_const, Finset.card_range, nsmul_eq_mul, a]

theorem relVal_sub_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R)
    (c : ℕ) :
    relVal x y - c ≤ ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
  have le : y ≤ y.shift c := fun _ => y.antitone_step (by simp)
  have meet : (x ⊓ y.shift c).HasIntegerJumps R :=
    ⟨fun a => by simp [step_inf, step_shift, hx.step_ceil, ← hy.step_ceil (a - c)],
      le_inf hx.isBounded.1 (hy.isBounded.1.trans le), inf_le_of_left_le hx.isBounded.2⟩
  have raised : relVal (y.shift c) y = c := by simp [relVal, le, val_eq_mean, mean_shift]
  have sum_eq : relVal x (y.shift c) =
      ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
    simpa only [step_shift, sub_right_comm] using hx.relVal_eq_sum meet
  linarith [relVal_triangle x (y.shift c) y]

theorem eventually_relVal_sq_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R)
    (hy : y.HasIntegerJumps R) (N : ℕ) : ∀ᶠ n in atTop, (relVal x y / (N + 1)) ^ 2 ≤
      ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d),
        relVal (x.step (R - d)) (y.step (R - i * N - d)) := by
  let gap (d i : ℕ) := relVal (x.step (R - d)) (y.step (R - i * N - d))
  let δ := relVal x y / (N + 1)
  have column (i) (mem : i ∈ Finset.range ⌈δ⌉₊) : δ ≤ ∑ d ∈ .range (2 * R), gap d i := calc
    _ = relVal x y - δ * N := by grind
    _ ≤ relVal x y - i * N := by grw [Nat.lt_ceil.1 (Finset.mem_range.1 mem)]
    _ ≤ _ := by simpa only [Nat.cast_mul] using relVal_sub_le_sum hx hy (i * N)
  filter_upwards [eventually_ge_atTop (2 * R + ⌈δ⌉₊)] with n large
  calc _ = δ * δ := sq δ
    _ ≤ ⌈δ⌉₊ * δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil δ) (div_nonneg (relVal_nonneg ..) (by positivity))
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range ⌈δ⌉₊, gap d i := by
        simpa [Finset.sum_comm (t := .range ⌈δ⌉₊)] using Finset.sum_le_sum column
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range (n + 1 - d), gap d i := by
        gcongr <;> grind [relVal_nonneg]
    _ ≤ _ := by gcongr <;> grind [Finset.sum_nonneg, relVal_nonneg]

variable (n R) in

noncomputable def Line.sections (ℓ : Line K) (z : M.Filtration) : M.Sub (Exponent n) :=
  ⨅ j : Fin (n + 1), ((z.step (R - j)).pow _).comap (ℓ.frame.slice n (n - j))

theorem Line.relVal_sections_le_conditionCount_sub (ℓ : Line K) (ν : ι ↪ OnePoint K)
    (large : card ι * (q + 1) + q ≤ n) {z : M.Filtration} {C : M.Sub (Exponent n)}
    (jets : ∀ G ∈ C, ∀ v i j, i + j ≤ q →
      moduleJet (ν v) (ℓ.jet G j) i ∈ (z.step (R - j)).toSubmodule) :
    relVal C (ℓ.sections n R z) ≤ conditionCount n R z - card ι * conditionCount q R z := by
  let S (j : ℕ) := z.step (R - j)
  let A (j : ℕ) := ((S j).pow _).comap (jointJetMatrix ν (fun _ => q + 1 - j) (n - j + 1))
  have slice (j : Fin (n + 1)) : C.map (ℓ.frame.slice n (n - j)) ≤ A j :=
    Sub.map_le_iff_forall_onTuples_mem.2 fun G hG => Sub.mem_comap.2 <|
      Sub.mem_box.2 fun ⟨v, i⟩ => jets G hG v i j (by omega)
  have codim (j : Fin (n + 1)) : relVal (A j) ((S j).pow (Fin (n - j + 1))) =
      (n + 1 - j : ℕ) * (1 - dim (S j)) - card ι * ((q + 1 - j : ℕ) * (1 - dim (S j))) := by
    have few : ∑ _ : ι, (q + 1 - j) ≤ n - j + 1 := by
      obtain late | early := lt_or_ge q j
      · simp [Nat.sub_eq_zero_of_le late]
      · grw [Nat.sub_le (q + 1)]
        simp
        omega
    rw [relVal_of_ge (Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))]
    simp [dim_comap_jointJetMatrix ν few, dim_pow, Nat.sub_add_comm j.is_le]
    ring
  calc _ ≤ ∑ j : Fin (n + 1), relVal (A j) ((S j).pow (Fin (n - j + 1))) :=
        relVal_iInf_comap_le slice
    _ = conditionCount n R z -
        card ι * ∑ j ∈ .range (n + 1), (q + 1 - j : ℕ) * (1 - dim (S j)) := by
        simp only [codim, conditionCount, Finset.sum_range, Finset.sum_sub_distrib,
          Finset.mul_sum, S]
    _ = _ := by
        congr 2
        exact Finset.eventually_constant_sum (fun j late => by simp [Nat.sub_eq_zero_of_le late])
          (by omega)

variable {s t : OnePoint 𝔽̄_[p]}

theorem eq_zero_of_jet_eq_zero {G : Exponent n → M.Carrier}
    (zero : ∀ j < n + 1, Line.jet (.inl t) G j = 0) : G = 0 := by
  ext1 ⟨k, i⟩
  have part : Point.part (∞ : Point K) G (n - k) = 0 :=
    eq_zero_of_moduleJet_eq_zero t fun _ _ => Point.moduleJet_part_eq_zero zero (by omega)
  simpa [Point.part, slice_origin] using congrFun part i

theorem sum_sub_dim_le_relVal_of_leading_mem {A : M.Sub (Exponent n)} {V : ℕ → ℕ → M.Sub Unit}
    (leading : ∀ G ∈ A, ∀ (d i j : ℕ) (_degree : d + i + j = n)
      (_across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
      (_along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G j) i' = 0),
      moduleJet s (Line.jet (.inl t) G j) i ∈ (V d i).toSubmodule) :
    ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (V d i)) ≤ relVal ⊤ A := by
  let row (c : Exponent n) := jetRow s (n - c.1 + 1) c.2 * (Line.frame (.inl t)).slice n (n - c.1)
  have reads (G : _ → M.Carrier) (c) :
      (row c).onTuples G () = moduleJet s (Line.jet (.inl t) G c.1) c.2 := by
    simp [row, onTuples_mul]
  have dim_le : relVal A ⊥ ≤ ∑ c : Exponent n, relVal (V (n - c.1 - c.2) c.2) ⊥ := by
    refine relVal_le_sum _ (fun c => toLex (c.1.1, c.2.1)) row ?_ ?_ <;>
      simp only [Sub.mem_iff_toSubmodule, reads, Sub.toSubmodule_bot, Submodule.mem_bot,
        Finset.mem_univ, forall_const, Sub.mem_bot (ι := Exponent n)]
    ·
      rintro G hG ⟨⟨j, _⟩, ⟨i, _⟩⟩ earlier
      have across (j') (lt : j' < j) : Line.jet (.inl t) G j' = 0 :=
        eq_zero_of_moduleJet_eq_zero s fun i' le =>
          earlier ⟨⟨j', by omega⟩, ⟨i', le⟩⟩ (Prod.Lex.left _ _ lt)
      have along (i') (lt : i' < i) : moduleJet s (Line.jet (.inl t) G j) i' = 0 :=
        earlier ⟨⟨j, _⟩, ⟨i', by omega⟩⟩ (Prod.Lex.right _ lt)
      exact leading G hG _ i j (by grind) across along
    ·
      exact fun G _ zero => eq_zero_of_jet_eq_zero (t := t) fun j le =>
        eq_zero_of_moduleJet_eq_zero s fun i lt => zero ⟨⟨j, le⟩, ⟨i, lt⟩⟩
  calc _ = ∑ j ∈ .range (n + 1), ∑ i ∈ .range (n - j + 1), (1 - dim (V (n - j - i) i)) := by
        let flip (c : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨n - c.1 - c.2, c.2⟩
        rw [Finset.sum_sigma', Finset.sum_sigma']
        apply Finset.sum_nbij' flip flip <;> grind
    _ = dim (⊤ : M.Sub (Exponent n)) - ∑ c : Exponent n, dim (V (n - c.1 - c.2) c.2) := by
        simp [dim_top, sum_sigma, Finset.sum_range]
    _ ≤ relVal ⊤ A := sub_le_sub_left (by simpa [relVal, dim_bot] using dim_le) _

structure Pencil (ℓ : Λ → Line K) where
  centre : Point K
  {ι : Type}
  [fintype : Fintype ι]
  line : ι → Λ
  direction : ι ↪ OnePoint K
  through_eq (v) : centre.through (direction v) = ℓ (line v)

attribute [instance] Pencil.fintype

variable {ℓ : Λ → Line 𝔽̄_[p]} {z : Λ → M.Filtration} (hz : ∀ l, (z l).HasIntegerJumps R)

local notation "𝓔" n:max => ⨅ l, Line.sections n R (ℓ l) (z l)

omit [Fintype Λ] in

theorem Pencil.injective_line (P : Pencil ℓ) : Injective P.line := fun v w eq =>
  P.direction.injective (P.centre.injective_through (by rw [P.through_eq, P.through_eq, eq]))

variable (z) in

noncomputable abbrev Pencil.hnFiltration (P : Pencil ℓ) : LimitBundleFiltration M.Filtration :=
  ParabolicBundle.hnFiltration P.direction (z ∘ P.line)

local notation "Γ[" P "]" =>
  parabolicSections (Pencil.direction P) (z ∘ Pencil.line P) fun _ => (R : ℝ)

theorem Pencil.part_mem_parabolicSections (P : Pencil ℓ) {G} (hG : G ∈ 𝓔 n) {d : ℕ} (le : d ≤ n) :
    P.centre.part G d ∈ Γ[P] (d + 1) := by
  refine mem_parabolicSections.2 fun v j _ => ?_
  have values : (ℓ (P.line v)).jet G j ∈ ((z (P.line v)).step (R - j)).pow _ :=
    Sub.mem_comap.1 (mem_iInf.1 (mem_iInf.1 hG _) ⟨j, by omega⟩)
  rw [jet_slice_point_eq_jet_slice_line _ G _ d (d - j) j, P.through_eq]
  exact Submodule.sum_smul_mem (t := .univ) _ _ fun k _ => Sub.mem_box.1 values k

theorem Pencil.moduleJet_jet_mem_step (P : Pencil ℓ) (off : s ∉ Set.range P.direction) {G}
    (hG : G ∈ 𝓔 n) {a j k : ℕ} (le : a + k + j ≤ n)
    (across : ∀ j' < j, (P.centre.through s).jet G j' = 0) :
    moduleJet (P.centre.position s) ((P.centre.through s).jet G (k + j)) a ∈
      (((P.hnFiltration z).fibre s).step ((R - k) * card P.ι - a)).toSubmodule := by
  let g := P.centre.part G (a + k + j)
  have g_mem : g ∈ Γ[P] (a + k + j + 1) := P.part_mem_parabolicSections hG le
  have lower (b) (lt : b < j) : moduleJet s g b = 0 :=
    Point.moduleJet_part_eq_zero across (by omega)
  rw [← jet_slice_point_eq_jet_slice_line s G P.centre (a + k + j) a (k + j) (by omega)]
  refine ((P.hnFiltration z).fibre s).antitone_step ?_
    (jet_mem_step_fibre_hnFiltration off rfl g_mem lower :)
  change (R - k : ℝ) * card P.ι - a ≤ ∑ _ : P.ι, (R : ℝ) - k * {v | P.direction v ≠ ∞}.ncard - a
  grw [Set.ncard_le_card]
  simp [sub_mul, mul_comm]

variable (ℓ) in

structure Crossings where
  {ι : Type}
  [fintype : Fintype ι]
  pencil : ι → Pencil ℓ
  injective_centre : Injective fun x => (pencil x).centre
  meets : Pairwise fun l l' => ∃ x v v', (pencil x).line v = l ∧ (pencil x).line v' = l'

attribute [instance] Crossings.fintype

variable (C : Crossings ℓ)

local notation "P" => C.pencil

theorem Crossings.sum_card_sub_one_mul_sum (f : Λ → ℝ) :
    ∑ x, (card (P x).ι - 1) * ∑ v, f ((P x).line v) = (card Λ - 1) * ∑ l, f l := by
  classical
  have pairs {ι : Type} [Fintype ι] (g : ι → ℝ) :
      (card ι - 1) * ∑ v, g v = ∑ w : ι × ι with w.1 ≠ w.2, g w.1 := by
    simp [Finset.filter_not, Finset.sum_filter, sum_prod_type, sub_mul, Finset.mul_sum]
  simp only [pairs, Finset.sum_sigma']
  let lines (φ : Σ x, (P x).ι × (P x).ι) : Λ × Λ := ((P φ.1).line φ.2.1, (P φ.1).line φ.2.2)
  refine Finset.sum_bij (fun φ _ => lines φ) ?distinct ?injective ?surjective fun _ _ => rfl
  case distinct => simp [lines, (Pencil.injective_line _).eq_iff]
  case injective =>
    rintro ⟨x, v, w⟩ ne ⟨x', v', w'⟩ - eq
    obtain ⟨first, second⟩ : (P x).line v = (P x').line v' ∧ (P x).line w = (P x').line w' :=
      Prod.mk.inj eq
    have centre : (P x).centre = (P x').centre := Point.eq_of_through_eq
      ((P x).direction.injective.ne (by simpa using ne))
      (by rw [Pencil.through_eq, first, Pencil.through_eq])
      (by rw [Pencil.through_eq, second, Pencil.through_eq])
    obtain rfl : x = x' := C.injective_centre centre
    rw [(P x).injective_line first, (P x).injective_line second]
  case surjective =>
    rintro ⟨l, l'⟩ ne
    obtain ⟨x, v, v', rfl, rfl⟩ := C.meets (by simpa using ne)
    exact ⟨⟨x, v, v'⟩, by simpa [(P x).injective_line.eq_iff] using ne, rfl⟩

variable (q) in
include hz in

theorem Crossings.eventually_relVal_le_conditionCount : ∀ᶠ n in atTop, relVal ⊤ (𝓔 n) ≤
    ∑ l, conditionCount n R (z l) -
      ∑ x, saving q R (z ∘ (P x).line) (((P x).hnFiltration z).fibre ∞) := by
  classical
  let On (l) := {φ : Σ x, (P x).ι // (P φ.1).line φ.2 = l}
  filter_upwards [eventually_all.2 fun l => eventually_ge_atTop (card (On l) * (q + 1) + q)]
    with n large
  let A := ⨅ c : C.ι × Fin (q + 1), (Γ[P c.1] (c.2 + 1)).comap ((P c.1).centre.frame.slice n c.2)
  have points : relVal ⊤ A ≤
      ∑ x, conditionCount q (∑ _ : (P x).ι, R) (((P x).hnFiltration z).fibre ∞) := calc
    _ ≤ ∑ x, ∑ d : Fin (q + 1), relVal ⊤ (Γ[P x] (d + 1)) := by
        grw [relVal_iInf_comap_le fun _ => le_top, sum_prod_type]
    _ = _ := Finset.sum_congr rfl fun x _ =>
        sum_codim_eq_conditionCount (P x).direction ∞ fun v => hz ((P x).line v)
  have lines (l) : relVal A ((ℓ l).sections n R (z l)) ≤
      conditionCount n R (z l) - card (On l) * conditionCount q R (z l) := by
    let position (φ : Σ x, (P x).ι) := (P φ.1).centre.position ((P φ.1).direction φ.2)
    have injective : Injective fun φ : On l => position φ := by
      rintro ⟨⟨x, v⟩, rfl⟩ ⟨⟨x', v'⟩, same⟩ eq
      have flag : ((P x).centre, (P x).direction v) = ((P x').centre, (P x').direction v') :=
        bijective_position_through.1 (Prod.ext eq (by simp only [Pencil.through_eq, same]))
      obtain ⟨centre, direction⟩ := Prod.mk.inj flag
      obtain rfl : x = x' := C.injective_centre centre
      obtain rfl : v = v' := (P x).direction.injective direction
      rfl
    refine (ℓ l).relVal_sections_le_conditionCount_sub ⟨_, injective⟩ (large l) ?_
    have low : q ≤ n := le_of_add_le_right (large l)
    rintro G hG ⟨⟨x, v⟩, rfl⟩ i j le
    have part : (P x).centre.part G (i + j) ∈ Γ[P x] (i + j + 1) :=
      Sub.mem_comap.1 (mem_iInf.1 hG (x, ⟨i + j, by omega⟩))
    have jet_eq : moduleJet ((P x).direction v) ((P x).centre.part G (i + j)) j =
        moduleJet (position ⟨x, v⟩) ((ℓ ((P x).line v)).jet G j) i := by
      rw [jet_slice_point_eq_jet_slice_line _ G _ (i + j) i j, Pencil.through_eq]
    exact jet_eq ▸ mem_parabolicSections.1 part v j (by omega)
  have flags : ∑ l, card (On l) * conditionCount q R (z l) =
      ∑ x, ∑ v, conditionCount q R (z ((P x).line v)) := by
    simpa [sum_sigma] using
      sum_fiberwise' (fun φ : Σ x, (P x).ι => (P φ.1).line φ.2) (conditionCount q R <| z ·)
  calc _ ≤ relVal ⊤ A + ∑ l, relVal A ((ℓ l).sections n R (z l)) := by
        grw [relVal_triangle _ A, ← Finset.inf_univ_eq_iInf, relVal_finset_inf_le_sum]
    _ ≤ _ := by
        grw [points, lines]
        simp only [saving, Function.comp_apply, Finset.sum_sub_distrib, flags]
        linarith

variable (ℓ) in

structure Transversal (t : OnePoint K) where
  {ι : Type}
  [fintype : Fintype ι]
  height : ι ↪ OnePoint K
  pencil : ι → Pencil ℓ
  notMem_range : .inl t ∉ Set.range ℓ
  centre_eq (y) : (pencil y).centre = (height y).map (t, ·)
  cover (l) : ∃ y v, (pencil y).line v = l

attribute [instance] Transversal.fintype

variable {t' : OnePoint 𝔽̄_[p]} (L : Transversal ℓ t) (L' : Transversal ℓ t')

local notation "Q" => L.pencil

local notation "τ" y:max => OnePoint.elim (L.height y) t fun _ => ∞

namespace Transversal

omit [Fintype Λ] in

theorem through_eq (y) :
    (Q y).centre.through (τ y) = .inl t ∧ (Q y).centre.position (τ y) = L.height y := by
  rw [L.centre_eq]
  exact (L.height y).rec ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩

omit [Fintype Λ] in

theorem notMem_range_direction (y) : τ y ∉ Set.range (Q y).direction := fun ⟨v, eq⟩ =>
  L.notMem_range ⟨_, by rw [← (Q y).through_eq v, eq, (L.through_eq y).1]⟩

theorem sum_sum_line_eq {A : Type} [AddCommMonoid A] (f : Λ → A) :
    ∑ y, ∑ v, f ((Q y).line v) = ∑ l, f l := by
  rw [← sum_sigma']
  refine Bijective.sum_comp (e := fun φ : Σ y, (Q y).ι => (Q φ.1).line φ.2) ⟨?_, ?_⟩ f
  · rintro ⟨y, v⟩ ⟨y', v'⟩ (eq : (Q y).line v = (Q y').line v')
    have centre : (Q y).centre = (Q y').centre := Point.eq_of_through_eq
      (fun eq => L.notMem_range_direction y ⟨v, eq⟩)
      (by rw [Pencil.through_eq, eq, Pencil.through_eq])
      ((L.through_eq y).1.trans (L.through_eq y').1.symm)
    rw [L.centre_eq, L.centre_eq] at centre
    obtain rfl : y = y' :=
      L.height.injective (Option.map_injective (Prod.mk_right_injective t) centre)
    rw [(Q y).injective_line eq]
  · simpa [Surjective] using L.cover

variable (z) in

protected noncomputable abbrev hnFiltration : LimitBundleFiltration M.Filtration :=
  hnFiltration L.height fun y => ((Q y).hnFiltration z).fibre (τ y)

end Transversal

local notation "ρ" => (∑ _ : Λ, R : ℕ)
local notation "h" z:max => LimitBundleFiltration.fibre (L.hnFiltration z) s
local notation "h'" z:max => LimitBundleFiltration.fibre (L'.hnFiltration z) s

include hz in

theorem Transversal.hasIntegerJumps : (h z).HasIntegerJumps (ρ) := by
  rw [← L.sum_sum_line_eq]
  exact hasIntegerJumps_fibre_hnFiltration _ _ fun _ =>
    hasIntegerJumps_fibre_hnFiltration _ _ fun _ => hz _

theorem Transversal.moduleJet_jet_mem_step (off : s ∉ Set.range L.height) {G} (hG : G ∈ 𝓔 n)
    {d i j k l : ℕ} (orders : k + j = l ∧ d + i + l = n)
    (across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
    (along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G l) i' = 0) :
    moduleJet s (Line.jet (.inl t) G l) i ∈ ((h z).step (ρ - k * card Λ - d)).toSubmodule := by
  obtain ⟨rfl, degree⟩ := orders
  let weight (y) := ((Q y).hnFiltration z).fibre (τ y)
  have parabolic : Line.jet (.inl t) G (k + j) ∈
      parabolicSections L.height weight (fun y => (R - k) * card (Q y).ι) _ := by
    refine mem_parabolicSections.2 fun y a _ => ?_
    obtain ⟨ray, height⟩ := L.through_eq y
    simpa only [ray, height] using (Q y).moduleJet_jet_mem_step (a := a) (j := j) (k := k)
      (L.notMem_range_direction y) hG (by omega) (by rwa [ray])
  have levels : ∑ y, (R - k : ℝ) * card (Q y).ι = ρ - k * card Λ := by
    simpa [mul_comm, sub_mul] using L.sum_sum_line_eq fun _ => (R - k : ℝ)
  simpa [levels] using!
    jet_mem_step_fibre_hnFiltration off (e := d) (k := 0) (by omega) parabolic along

variable (eq_or_axes : t = t' ∨ s = ∞ ∧ s(t, t') = s(.some 0, ∞)) (off : s ∉ Set.range L.height)
  (off' : s ∉ Set.range L'.height)

include eq_or_axes off off' in

theorem leading_jet_mem_inf {G : Exponent n → M.Carrier} (hG : G ∈ 𝓔 n) (d i j : ℕ)
    (degree : d + i + j = n) (across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
    (along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G j) i' = 0) :
    moduleJet s (Line.jet (.inl t) G j) i ∈
      ((h z).step (ρ - d) ⊓ (h' z).step (ρ - i * card Λ - d)).toSubmodule := by
  refine Sub.mem_inf.2 ⟨by simpa using!
    L.moduleJet_jet_mem_step off hG (k := 0) ⟨j.zero_add, degree⟩ across along, ?_⟩
  change moduleJet s (Line.jet (.inl t) G j) i ∈ ((h' z).step (ρ - i * card Λ - d)).toSubmodule
  obtain rfl | ⟨rfl, axes⟩ := eq_or_axes
  ·
    exact ((L'.hnFiltration z).fibre s).antitone_step (by grw [← i.zero_le])
      (L'.moduleJet_jet_mem_step off' hG (k := 0) (by omega) across along)
  rw [moduleJet_jet_eq_of_axes G axes (by omega)]
  have lower (j') (lt : j' < j) : moduleJet (∞ : OnePoint K) (Line.jet (.inl t') G i) j' = 0 := by
    rw [← moduleJet_jet_eq_of_axes G axes (by omega), across j' lt]
    simp [moduleJet]
  exact L'.moduleJet_jet_mem_step off' hG (j := 0) (by omega) nofun lower

include hz eq_or_axes off off' in

theorem eventually_conditionCount_add_le_relVal : ∀ᶠ n in atTop,
    conditionCount n (ρ) (h z) + (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ relVal ⊤ (𝓔 n) := by
  let S (d : ℕ) := (h z).step (ρ - d)
  let S' (d i : ℕ) := (h' z).step (ρ - i * card Λ - d)
  filter_upwards [eventually_relVal_sq_le_sum (L.hasIntegerJumps hz) (L'.hasIntegerJumps hz)
    (card Λ)] with n gaps
  calc _ ≤ ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (S d ⊓ S' d i)) := by
        grw [gaps]
        simp [conditionCount, relVal, S, S', mul_sub]
    _ ≤ relVal ⊤ (𝓔 n) := sum_sub_dim_le_relVal_of_leading_mem fun _ =>
        leading_jet_mem_inf L L' eq_or_axes off off'

variable (z)

noncomputable def Pencil.excess (A : Pencil ℓ) : ℝ :=
  ‖A.hnFiltration z‖ ^ 2 - ∑ v, ‖z (A.line v)‖ ^ 2

noncomputable def Crossings.chernNumber : ℝ := ∑ l, ‖z l‖ ^ 2 + ∑ x, (P x).excess z

theorem Transversal.mean_fibre_hnFiltration : (h z).mean = ∑ l, (z l).mean := by
  simpa only [Transversal.hnFiltration, ParabolicBundle.mean_fibre_hnFiltration] using!
    L.sum_sum_line_eq (z · |>.mean)

omit [Fintype Λ] in
variable (M s) in

theorem Transversal.eventually_inv_smul : ∀ᶠ k : ℕ in atTop, ∀ z : Λ → M.Filtration,
    letI c := (p ^ k.factorial : NNReal)⁻¹
    h (c • z ·) = c • h z := by
  filter_upwards [eventually_fibre_hnFiltration_inv_smul L.height s,
    eventually_all.2 fun y => eventually_fibre_hnFiltration_inv_smul (Q y).direction (τ y)]
    with k along across z
  simp only [Transversal.hnFiltration, Pencil.hnFiltration, comp_def, across, along]

namespace Crossings

include eq_or_axes off off'

variable {z} in
include hz in

theorem chernNumber_add_relVal_sq_le_of_hasIntegerJumps :
    C.chernNumber z + 2 * (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ ‖h z‖ ^ 2 := by
  let b (l) := R * (R - 2 * (z l).mean)
  let H (x) := ((P x).hnFiltration z).fibre ∞
  have point (x) : ∀ᶠ q in atTop, 2 * saving q R (z ∘ (P x).line) (H x) =
      (P x).excess z + (card (P x).ι - 1) * ∑ v, b ((P x).line v) := by
    rw [Pencil.excess, ← norm_fibre_hnFiltration _ _ ∞]
    exact eventually_two_mul_saving (fun _ => hz _)
      (hasIntegerJumps_fibre_hnFiltration _ _ fun _ => hz _) (mean_fibre_hnFiltration ..)
  obtain ⟨q, point⟩ := (eventually_all.2 point).exists
  have points : 2 * ∑ x, saving q R (z ∘ (P x).line) (H x) =
      ∑ x, (P x).excess z + (card Λ - 1) * ∑ l, b l := by
    simp only [← C.sum_card_sub_one_mul_sum, Finset.mul_sum _ _ (2 : ℝ), point,
      Finset.sum_add_distrib]
  have lines : ∀ᶠ n in atTop, 2 * saving n R z (h z) =
      ‖h z‖ ^ 2 - ∑ l, ‖z l‖ ^ 2 + (card Λ - 1) * ∑ l, b l :=
    eventually_two_mul_saving hz (L.hasIntegerJumps hz) (L.mean_fibre_hnFiltration z)
  have counts : ∀ᶠ n in atTop, ∑ x, saving q R (z ∘ (P x).line) (H x) +
      (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ saving n R z (h z) := by
    filter_upwards [eventually_conditionCount_add_le_relVal hz L L' eq_or_axes off off',
      C.eventually_relVal_le_conditionCount q hz] with n lower upper
    rw [saving]
    linarith
  obtain ⟨n, lines, counts⟩ := (lines.and counts).exists
  rw [chernNumber]
  linarith only [counts, points, lines]

theorem chernNumber_add_relVal_sq_le :
    C.chernNumber z + 2 * (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ ‖h z‖ ^ 2 := by
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    exact C.chernNumber_add_relVal_sq_le_of_hasIntegerJumps jumps L L' eq_or_axes off off'
  | scale =>
    filter_upwards [L.eventually_inv_smul M s, L'.eventually_inv_smul M s,
      eventually_all.2 fun x => eventually_fibre_hnFiltration_inv_smul (P x).direction s]
      with k ray ray' points w le
    set c := (p ^ k.factorial : NNReal)⁻¹
    have chern : C.chernNumber (c • w ·) = c ^ 2 * C.chernNumber w := by
      simp only [chernNumber, Pencil.excess, ← norm_fibre_hnFiltration _ _ s, comp_def, points,
        CatZeroCone.norm_smul, mul_pow, ← Finset.mul_sum, ← mul_sub, ← mul_add]
    rw [ray, ray', chern, relVal_smul, CatZeroCone.norm_smul]
    linear_combination (c : ℝ) ^ 2 * le
  | closed =>
    unfold chernNumber Pencil.excess Transversal.hnFiltration Pencil.hnFiltration
    simp only [relVal, val_eq_mean]
    exact isClosed_le (by fun_prop) (by fun_prop)

omit eq_or_axes off off'

theorem chernNumber_le : C.chernNumber z ≤ ‖L.hnFiltration z‖ ^ 2 := by
  obtain ⟨s, off⟩ := (Set.finite_range L.height).exists_notMem
  have slack := C.chernNumber_add_relVal_sq_le z L L (.inl rfl) off off
  rw [norm_fibre_hnFiltration] at slack
  exact le_of_add_le_of_nonneg_left slack (by positivity)

theorem fibre_hnFiltration_eq_of_norm_sq_le_chernNumber (axes : s(t, t') = s(.some 0, ∞))
    (off : ∞ ∉ Set.range L.height) (off' : ∞ ∉ Set.range L'.height)
    (tight : ‖(L.hnFiltration z).fibre ∞‖ ^ 2 ≤ C.chernNumber z) :
    (L.hnFiltration z).fibre ∞ = (L'.hnFiltration z).fibre ∞ := by
  refine eq_of_le_of_mean_le (le_of_relVal_nonpos (le_of_eq ?_))
    (by simp [Transversal.mean_fibre_hnFiltration])
  have slack := C.chernNumber_add_relVal_sq_le z L L' (.inr ⟨rfl, axes⟩) off off'
  grw [tight] at slack
  simpa [mul_nonpos_iff_pos_imp_nonpos, Nat.cast_add_one_ne_zero] using slack

end Crossings

end ModP.Plane
