module

public import Lib.ValuedLattice.Basic

@[expose] public section

open MetricLattice CompleteMetricLattice

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {S : Sublattice L}

theorem IsClosed.sInf_mem_of_directedOn {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] {C s : Set L} (closed : IsClosed C) (subset : s ⊆ C)
    (nonempty : s.Nonempty) (directed : DirectedOn (· ≥ ·) s) : sInf s ∈ C := by
  have := nonempty.to_subtype
  have := directed.isCodirectedOrder
  have limit := InfConvergenceClass.tendsto_coe_atBot_isGLB _ s (isGLB_sInf s)
  exact closed.mem_of_tendsto limit (.of_forall fun a => subset a.2)

theorem CompleteMetricLattice.exists_minimal_of_isClosed {s : Set L} (closed : IsClosed s) :
    ∀ b ∈ s, ∃ a ≤ b, Minimal (· ∈ s) a :=
  zorn_ge_nonempty₀ s fun c subset chain b mem =>
    ⟨sInf c, closed.sInf_mem_of_directedOn subset ⟨b, mem⟩ chain.directedOn, fun _ => sInf_le⟩

@[reducible] noncomputable def CompleteMetricLattice.ofClosure {s : Set L} (bot : ⊥ ∈ s)
    (top : ⊤ ∈ s) : CompleteMetricLattice (closure (latticeClosure s)) where
  toLattice := Subtype.lattice
    (fun _ _ ha hb => map_mem_closure₂ continuous_sup ha hb isSublattice_latticeClosure.supClosed)
    (fun _ _ ha hb => map_mem_closure₂ continuous_inf ha hb isSublattice_latticeClosure.infClosed)
  toBoundedOrder := Subtype.boundedOrder
    (subset_closure (subset_latticeClosure bot)) (subset_closure (subset_latticeClosure top))
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := dist_eq a.1 b.1
  toCompleteSpace := isClosed_closure.completeSpace_coe
  val_bot := val_bot (L := L)

theorem MetricLatticeHom.exists_extension_of_dense (dense : Dense (S : Set L)) {g : L → L'}
    (mono : Monotone g) (top_le : val (⊤ : L') ≤ val (⊤ : L))
    (val_eq : ∀ a ∈ S, val (g a) = val a) :
    ∃ f : MetricLatticeHom L L', ∀ a ∈ S, f a = g a := by
  have dist_le (a b : S) : dist (g a) (g b) ≤ dist a.1 b :=
    dist_apply_le_of_val_sub_le mono <| by
      rw [val_eq _ (S.sup_mem a.2 b.2), val_eq _ (S.inf_mem a.2 b.2)]
  replace dense := dense.denseRange_val
  obtain ⟨f, continuous, f_apply⟩ := dense.exists_continuous_extension dist_le
  have monotone : Monotone f := .of_map_inf_le_left <|
    dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun a b => by
      simpa only [f_apply ⟨_, S.inf_mem a.2 b.2⟩, f_apply] using mono inf_le_left
  have val_map (x : L) : val (f x) = val x :=
    dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
      rw [f_apply, val_eq _ a.2]
  have map_top' : f ⊤ = ⊤ := eq_top_of_val_top_le (top_le.trans (val_map ⊤).ge)
  exact ⟨{ toFun := f, monotone' := monotone, val_map, map_top' }, fun a ha => f_apply ⟨a, ha⟩⟩
