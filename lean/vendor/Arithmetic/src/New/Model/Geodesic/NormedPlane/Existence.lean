module

public import New.Model.Geodesic.Basic
public import New.Model.Geodesic.RandomPoint

@[expose] public section

open Filter Topology Set NumberField

namespace Tensor

open RandomPoint

variable {K P : Type} [Field K] [NumberField K]

namespace Functional

variable {f : Functional (𝓞 K) Plane} {L σ : ℝ}

theorem nonempty_geodesicFunctional_of_axis (hσ : 0 < σ)
    (bounds : ∀ p q, f.dist p q ∈ Icc |q.2 - p.2| (L * |q.1 - p.1| + |q.2 - p.2|))
    (axis : ∀ x x', f.dist (x, 0) (x', 0) = |x' - x| * σ) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  have up : f.HasSpeedAlong (0, 1) 1 := fun (x, y) s => by simpa using bounds (x, y) (x, y + s)
  have bounded (p w) : f.dist p (p + w) ≤ L * |w.1| + |w.2| := by simpa using (bounds p (p + w)).2
  have across : f.HasSpeedAlong (1, 0) σ := fun (x, y) s => by
    rw [← up.comap_add_smul bounded (-y)]
    simp [axis]
  have invariant (p : Plane) : f.comap (· + p) = f :=
    calc _ = (f.comap (· + p.2 • (0, 1))).comap (· + p.1 • (1, 0)) := by
          simp [Function.comp_def, add_assoc]
      _ = f := by rw [up.comap_add_smul bounded, across.comap_add_smul bounded]
  obtain ⟨N, eq⟩ : ∃ N : Plane → ℝ, ∀ p q, f.dist p q = N (q - p) :=
    ⟨f.dist 0, fun p q => by simpa using congrArg (dist · 0 (q - p)) (invariant p)⟩
  have zero : N 0 = 0 := by simpa using (eq 0 0).symm
  have add_le (v w) : N (v + w) ≤ N v + N w := by simpa [eq] using f.dist_triangle 0 v (v + w)
  have shrink (w : Plane) {r : ℝ} (hr : r ∈ Icc 0 1) : N (r • w) ≤ r * N w := by
    simpa [eq, zero, Prod.smul_def, Prod.sub_def] using f.dist_le_of_isBetween hr
      (across.isBetween (w.1, 0) 0 (-w.1) hr) (up.isBetween (w.1, 0) 0 w.2 hr)
  have smul_le (t : ℝ) (w) : N (t • w) ≤ |t| * N w := by
    wlog ht : 0 ≤ t generalizing t
    · have symm : N (t • w) = N (-t • w) := by simpa [eq] using f.dist_comm 0 (t • w)
      simpa [symm] using this (-t) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have pos := ht.trans_lt hn
    calc N (t • w) = N (∑ _ : Fin n, (t / n) • w) := by
          simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ pos.ne']
      _ ≤ ∑ _ : Fin n, t / n * N w := by
          grw [Finset.le_sum_of_subadditive N zero.le add_le,
            shrink w (unitInterval.div_mem ht pos.le hn.le)]
      _ = _ := by simp [abs_of_nonneg ht, field]
  refine ⟨f, .ofSMulLE N zero add_le smul_le, fun (x, y) ne => show 0 < N (x, y) from ?_, eq⟩
  obtain rfl | slanted := eq_or_ne y 0
  · calc 0 < |x| * σ := by simpa [hσ] using ne
      _ = N (x, 0) := by simpa [eq] using (axis 0 x).symm
  · calc 0 < |y| := abs_pos.2 slanted
      _ ≤ N (x, y) := by simpa [eq] using (bounds 0 (x, y)).1

variable {η η' r : ℝ}

variable (K L η) in

def ruledStrips : Set (Functional (𝓞 K) Plane) :=
  {f | ∀ p q, f.dist p q ≤ L * |q.1 - p.1| + |q.2 - p.2|} ∩
    {f | ∀ p q, |p.2| ≤ η → |q.2| ≤ η → |q.2 - p.2| ≤ f.dist p q}

theorem isClosed_ruledStrips : IsClosed (ruledStrips K L η) := by
  simp only [ruledStrips, Set.ofPred_forall]
  apply IsClosed.inter <;> repeat refine isClosed_iInter fun _ => ?_
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

variable (f) in

noncomputable abbrev magnify (c : Plane) (hr : 0 < r) : Functional (𝓞 K) Plane :=
  (f.comap (r • · + c)).scale (inv_pos.2 hr)

theorem magnify_mem_ruledStrips (hf : f ∈ ruledStrips K L η) (u) (hr : 0 < r) (le : r * η' ≤ η) :
    f.magnify (u, 0) hr ∈ ruledStrips K L η' := by
  let A (p : Plane) := r • p + (u, 0)
  have inside {p : Plane} (hp : |p.2| ≤ η') : |(A p).2| ≤ η := by
    grw [← le, ← hp]
    simp [A, abs_of_pos hr]
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · simpa [A, inv_mul_le_iff₀ hr, ← mul_sub, abs_of_pos hr, mul_add, mul_left_comm]
      using hf.1 (A p) (A q)
  · simpa [A, le_inv_mul_iff₀ hr, ← mul_sub, abs_of_pos hr]
      using hf.2 (A p) (A q) (inside hp) (inside hq)

theorem nonempty_geodesicFunctional_of_strip (hf : f ∈ ruledStrips K L η) (hη : 0 < η)
    (apart : 0 < f.dist (0, 0) (1, 0)) : Nonempty (GeodesicFunctional (𝓞 K)) := by
  have compact : IsCompact (ruledStrips K L η) :=
    isCompact_of_dist_le isClosed_ruledStrips 0 fun p => ⟨_, fun g hg => hg.1 0 p⟩
  obtain ⟨g, hg, widest⟩ :=
    compact.exists_isMaxOn ⟨f, hf⟩ (continuous_dist (0, 0) (1, 0)).continuousOn
  set σ := g.dist (0, 0) (1, 0)
  have hσ : 0 < σ := apart.trans_le (widest hf)
  have part {u w} (hu : 0 ≤ u) (le : u ≤ w) (hw : w ≤ 1) : g.dist (u, 0) (w, 0) ≤ (w - u) * σ := by
    obtain rfl | lt := le.eq_or_lt
    · simp
    have mem : g.magnify (u, 0) (sub_pos.2 lt) ∈ ruledStrips K L η :=
      magnify_mem_ruledStrips hg _ _ (mul_le_of_le_one_left hη.le (by linarith))
    simpa [inv_mul_le_iff₀, lt] using widest mem
  have segment {u w} (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
      g.dist (u, 0) (w, 0) = |w - u| * σ := by
    wlog le : u ≤ w generalizing u w
    · rw [g.dist_comm, abs_sub_comm, this hw hu (le_of_not_ge le)]
    rw [abs_of_nonneg (sub_nonneg.2 le)]
    linarith [part le_rfl hu.1 hu.2, part hu.1 le hw.2, part hw.1 hw.2 le_rfl,
      g.dist_triangle (0, 0) (u, 0) (1, 0), g.dist_triangle (u, 0) (w, 0) (1, 0)]
  let Z (s : ℝ) := g.magnify (2⁻¹, 0) (Real.exp_pos s)
  have small (x) : Tendsto (Real.exp · * x) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const x
  have wide (η') : ∀ᶠ s in atBot, Z s ∈ ruledStrips K L η' :=
    ((small η').eventually_le_const hη).mono fun s => magnify_mem_ruledStrips hg _ _
  obtain ⟨h, -, limit⟩ := compact.exists_mapClusterPt (le_principal_iff.2 (wide η))
  have bounds (p q : Plane) : h.dist p q ∈ Icc |q.2 - p.2| (L * |q.1 - p.1| + |q.2 - p.2|) :=
    have ⟨upper, lower⟩ := isClosed_ruledStrips.mem_of_mapClusterPt limit (wide (max |p.2| |q.2|))
    ⟨lower p q (le_max_left ..) (le_max_right ..), upper p q⟩
  have axis (x x') : h.dist (x, 0) (x', 0) = |x' - x| * σ := by
    have inside (x) : ∀ᶠ s in atBot, Real.exp s * x + 2⁻¹ ∈ Icc 0 1 :=
      ((small x).add_const _).eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))
    refine (isClosed_eq (continuous_dist ..) continuous_const).mem_of_mapClusterPt limit ?_
    filter_upwards [inside x, inside x'] with s hx hx'
    simp [Z, segment hx hx', ← mul_sub, σ, mul_assoc]
  exact nonempty_geodesicFunctional_of_axis hσ bounds axis

variable {G : Functional (𝓞 K) P}

theorem abs_dist_sub_dist_le (G : Functional (𝓞 K) P) (q p p' : P) :
    |G.dist q p' - G.dist q p| ≤ G.dist p p' := by
  grind [G.dist_triangle q p p', G.dist_triangle q p' p, G.dist_comm p p']

theorem IsBetween.gromovProduct_le {a c b : P} (h : G.IsBetween r a c b) (q : P) :
    G.gromovProduct q a b ≤ G.dist q c := by
  rw [gromovProduct]
  linarith [G.dist_triangle q c a, G.dist_triangle q c b, G.dist_comm c a, h.left, h.right]

theorem exists_polarCoordinates (G : Functional (𝓞 K) P) (q : P) : ∃ E : Functional (𝓞 K) (P × ℝ),
    (∀ p p' y z, E.dist (p, y) (p', z) ≤ 3 * G.dist p p' + |z - y|) ∧
    ∀ ⦃p p' y z⦄, y ∈ Icc 0 (G.dist q p) → z ∈ Icc 0 (G.dist q p') →
      max |z - y| (y + z - 2 * G.gromovProduct q p p') ≤ E.dist (p, y) (p', z) := by
  obtain ⟨E, hE⟩ := G.exists_isMeanExtension
  have fraction (p y) : ∃ r ∈ Icc 0 1, r * G.dist q p = max 0 (min y (G.dist q p)) :=
    intermediate_value_Icc zero_le_one (f := (· * G.dist q p)) (by fun_prop)
      (by simp [G.dist_nonneg])
  choose r hr radius using fraction
  let R (p y) := along q p (r p y)
  refine ⟨E.comap fun x => R x.1 x.2, fun p p' y z => ?upper, fun p p' y z hy hz => ?lower⟩
  case upper =>
    grw [dist_comap, hE.dist_along_le (hr ..) (hr ..), radius, radius]
    grind [G.abs_dist_sub_dist_le q p p']
  case lower =>
    have ray {p y} (hy : y ∈ Icc 0 (G.dist q p)) :
        E.dist (of q) (R p y) = y ∧ E.dist (R p y) (of p) = G.dist q p - y := by
      simpa [isBetween_iff, hE.dist_of, sub_mul, radius, hy.1, hy.2] using
        hE.isBetween_along (hr p y) q p
    have radii : |z - y| ≤ E.dist (R p y) (R p' z) := by
      simpa [ray hy, ray hz] using E.abs_dist_sub_dist_le (of q) (R p y) (R p' z)
    have detour : G.dist p p' ≤ G.dist q p - y + E.dist (R p y) (R p' z) + (G.dist q p' - z) := by
      grw [← (ray hy).2, ← (ray hz).2, E.dist_comm _ (of p), ← E.dist_triangle, ← E.dist_triangle,
        hE.dist_of]
    rw [dist_comap, gromovProduct]
    exact max_le radii (by linarith)

theorem nonempty_geodesicFunctional_of_gromovProduct_lt {F : Functional (𝓞 K) P} {q a a' b : P}
    (gap : F.gromovProduct q a a' < min (F.gromovProduct q a b) (F.gromovProduct q a' b)) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  obtain ⟨E, upper, lower⟩ := G.exists_polarCoordinates (of q)
  obtain ⟨ρ, above, below⟩ := exists_between gap
  rw [lt_min_iff] at below
  have pos : 0 < ρ := (F.gromovProduct_nonneg ..).trans_lt above
  obtain ⟨c, lt, apart⟩ : ∃ c, ρ < F.gromovProduct q c b ∧ 0 < E.dist (of c, ρ) (of b, ρ) := by
    have reach {x} (lt : ρ < F.gromovProduct q x b) : ρ ∈ Icc 0 (G.dist (of q) (of x)) := by
      grind [gromovProduct, hG.dist_of, F.dist_triangle q x b]
    have parted : ρ + ρ - 2 * F.gromovProduct q a a' ≤ E.dist (of a, ρ) (of a', ρ) := by
      simpa [gromovProduct, hG.dist_of] using
        le_of_max_le_right (lower (reach below.1) (reach below.2))
    by_contra! together
    linarith [together a below.1, together a' below.2,
      E.dist_triangle (of a, ρ) (of b, ρ) (of a', ρ), E.dist_comm (of a', ρ) (of b, ρ)]
  let γ (u : ℝ) := along c b (projIcc 0 1 zero_le_one u)
  have lipschitz (u v) : G.dist (γ u) (γ v) ≤ F.dist c b * |v - u| := by
    grw [hG.dist_along_le (Subtype.prop _) (Subtype.prop _), ← sub_mul, abs_mul,
      abs_projIcc_sub_projIcc]
    simp [mul_comm, abs_of_nonneg (F.dist_nonneg c b)]
  have long (u) : F.gromovProduct q c b ≤ G.dist (of q) (γ u) := by
    simpa [gromovProduct, hG.dist_of] using
      (hG.isBetween_along (Subtype.prop _) c b).gromovProduct_le (of q)
  let η := min ρ (F.gromovProduct q c b - ρ)
  have inside {p : Plane} (hp : |p.2| ≤ η) : ρ + p.2 ∈ Icc 0 (G.dist (of q) (γ p.1)) := by
    grind [long p.1]
  let f := E.comap fun p : Plane => (γ p.1, ρ + p.2)
  have strip : f ∈ ruledStrips K (3 * F.dist c b) η := by
    refine ⟨fun p p' => ?_, fun p p' hp hp' => ?_⟩
    · grw [dist_comap, upper, lipschitz, add_sub_add_left_eq_sub, mul_assoc]
    · simpa [f] using le_of_max_le_left (lower (inside hp) (inside hp'))
  exact nonempty_geodesicFunctional_of_strip strip (lt_min pos (sub_pos.2 lt))
    (by simpa [f, γ] using apart)

end Functional

theorem HasNonTreeFunctional.nonempty_geodesicFunctional (h : HasNonTreeFunctional K) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  obtain ⟨F, not_tree⟩ := h
  have gap : F.gromovProduct 3 0 2 < min (F.gromovProduct 3 0 1) (F.gromovProduct 3 2 1) := by
    grind [F.dist_comm, Functional.gromovProduct]
  exact F.nonempty_geodesicFunctional_of_gromovProduct_lt gap

end Tensor
