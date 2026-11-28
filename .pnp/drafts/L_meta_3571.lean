import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_3571

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership
open PEqualNP.TopForm

private def appendGate (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]

private theorem wireSupport (gs : List Gate)
    (fan : ∀ g ∈ gs, g.inputs.length ≤ 2) (n : ℕ) (T : Finset ℕ) :
    ∃ U : Finset ℕ, U.card ≤ T.card+gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ U, x.getD i false = y.getD i false) →
        ∀ i ∈ T, (gs.foldl appendGate x).getD i false = (gs.foldl appendGate y).getD i false := by
  induction gs generalizing n T with
  | nil => exact ⟨T, by simp, fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U, hcard, hU⟩ := ih (fun g' hg' => fan g' (List.mem_cons_of_mem _ hg')) (n+1) T
    let V := if n ∈ U then U.erase n ∪ g.inputs.toFinset else U
    have hcardV : V.card ≤ U.card+1 := by
      by_cases hn : n ∈ U
      · simp only [V, ite_eq_left hn]
        have hc := Finset.card_union_le (U.erase n) g.inputs.toFinset
        have he := Finset.card_erase_of_mem hn
        have hpos := Finset.card_pos.mpr ⟨n,hn⟩
        have hi := g.inputs.toFinset_card_le
        have hg := fan g (List.mem_cons_self ..)
        omega
      · simp [V,hn]
    refine ⟨V, by simp only [List.length_cons]; omega, ?_⟩
    intro x y hx hy hxy
    apply hU (appendGate x g) (appendGate y g) (by simp [appendGate,hx]) (by simp [appendGate,hy])
    intro i hi
    rcases lt_trichotomy i n with h | rfl | h
    · have mem : i ∈ V := by
        by_cases hn : n ∈ U
        · simp only [V, ite_eq_left hn]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h.ne,hi⟩)
        · simpa [V,hn] using hi
      simpa only [appendGate, List.getD_append _ _ _ _ (hx ▸ h : i < x.length),
        List.getD_append _ _ _ _ (hy ▸ h : i < y.length)] using hxy i mem
    · have eq : g.inputs.map (fun i => x.getD i false) = g.inputs.map (fun i => y.getD i false) := by
        apply List.map_congr_left
        intro j hj
        apply hxy
        simp [V,hi,hj]
      simp only [appendGate, List.getD_append_right _ _ _ _ (le_of_eq hx),
        List.getD_append_right _ _ _ _ (le_of_eq hy), hx, hy, Nat.sub_self, List.getD_cons_zero, eq]
    · rw [List.getD_eq_default _ _ (by simp [appendGate,hx]; omega),
          List.getD_eq_default _ _ (by simp [appendGate,hy]; omega)]

theorem sensitive_size_bound {n : ℕ} (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (sens : ∀ i : Fin n, ∃ x : Fin n → Bool,
      C.eval (List.ofFn x) ≠ C.eval (List.ofFn (Function.update x i false))) :
    n ≤ C.size + 1 := by
  classical
  obtain ⟨U, card, agree⟩ := wireSupport C.gates fan n {C.output}
  have all : Finset.range n ⊆ U := by
    intro k hk
    have hkn := Finset.mem_range.mp hk
    let i : Fin n := ⟨k, hkn⟩
    by_contra habs
    obtain ⟨x, hx⟩ := sens i
    apply hx
    apply agree _ _ (by simp) (by simp) _ _ (Finset.mem_singleton_self _)
    intro j hj
    by_cases hjn : j < n
    · have hne : (⟨j,hjn⟩ : Fin n) ≠ i := by
        intro h
        have eq : j = k := congrArg Fin.val h
        exact habs (eq ▸ hj)
      simp [List.getD_eq_getElem?_getD, hjn, Function.update_of_ne hne]
    · simp [List.getD_eq_getElem?_getD, hjn]
  have h := Finset.card_le_card all
  simpa only [Finset.card_range, Finset.card_singleton, Nat.add_comm 1,
    Circuit.size] using h.trans card

private abbrev star : SimpleGraph (Fin 3) := edgeGraph 3 [(0, 1), (0, 2)]

private def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩], 4⟩

private theorem witnessComputes : circuitFun 3 witness = graphFun star ∅ := by
  funext x
  have checked : ∀ y : Fin 3 → Bool, circuitFun 3 witness y = graphFun star ∅ y := by decide
  exact checked x

private theorem everyInputMatters : ∀ i : Fin 3, ∃ x : Fin 3 → Bool,
    graphFun star ∅ x ≠ graphFun star ∅ (Function.update x i false) := by decide

private theorem witnessLeast : IsLeastAO star witness := by
  refine ⟨by decide, witnessComputes, ?_⟩
  intro other ao computes
  have bound := sensitive_size_bound other (fun g hg => (ao.2.2 g hg).le)
    (fun i => by
      obtain ⟨x, hx⟩ := everyInputMatters i
      exact ⟨x, by simpa only [← computes, circuitFun] using hx⟩)
  change 2 ≤ other.size
  omega

private theorem noRemainingEdges :
    ¬ ∃ p q : Fin 3, (star.deleteEdges (star.incidenceSet 0)).Adj p q := by
  rintro ⟨p, q, adj⟩
  obtain ⟨adj, notIncident⟩ := SimpleGraph.deleteEdges_adj.mp adj
  apply notIncident
  have allIncident : ∀ p q : Fin 3, star.Adj p q → (0 : Fin 3) = p ∨ (0 : Fin 3) = q := by decide
  exact SimpleGraph.mk'_mem_incidenceSet_iff.mpr ⟨adj, allIncident p q adj⟩

theorem counterexample
    (claim : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∃ c : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → c u ≠ c v) →
      NoFourCycle G → 2 ≤ G.edgeFinset.card →
      ∀ C : Circuit, IsLeastAO G C → ∀ z : Fin n,
        (∃ j < C.gates.length, (gateAt C j).op = GateOp.and ∧
          (z : ℕ) ∈ (gateAt C j).inputs) →
        ∃ D : Circuit, IsAO2 n D ∧
          circuitFun n D = (fun y : Fin n → Bool =>
            @decide (∃ a b : Fin n, (G.deleteEdges (G.incidenceSet z)).Adj a b ∧
              y a = true ∧ y b = true) (Classical.propDecidable _)) ∧
          D.size + G.degree z ≤ C.size ∧
          ((∃ p q : Fin n, (G.deleteEdges (G.incidenceSet z)).Adj p q) →
            (∃ S : Finset (Fin n),
              PEqualNP.MetaComplexity.CoverPromise.IsVertexCover
                (G.deleteEdges (G.incidenceSet z)) S ∧
              ∀ T : Finset (Fin n),
                PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G T →
                S.card < T.card) → D.size + G.degree z + 1 ≤ C.size)) : False := by
  have bipartite : ∃ c : Fin 3 → Bool, ∀ u v : Fin 3, star.Adj u v → c u ≠ c v :=
    ⟨fun v => v == 0, by decide⟩
  have usesCenter : ∃ j < witness.gates.length,
      (gateAt witness j).op = GateOp.and ∧ (0 : ℕ) ∈ (gateAt witness j).inputs :=
    ⟨1, by decide, by decide, by decide⟩
  obtain ⟨D, _, _, _, extraSaving⟩ :=
    claim 3 star bipartite (by decide) (by decide) witness witnessLeast 0 usesCenter
  have impossible := extraSaving (fun edge => (noRemainingEdges edge).elim)
  have degree : star.degree (0 : Fin 3) = 2 := by decide
  have size : witness.size = 2 := rfl
  omega

end PEqualNP.Outside.L_meta_3571

theorem PEqualNP.Outside.L_meta_3571 : (¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∃ c : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → c u ≠ c v) → PEqualNP.TopForm.NoFourCycle G → 2 ≤ G.edgeFinset.card → ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsLeastAO G C → ∀ z : Fin n, (∃ j < C.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (z : ℕ) ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 n D ∧ PEqualNP.MetaComplexity.circuitFun n D = (fun y : Fin n → Bool => @decide (∃ a b : Fin n, (G.deleteEdges (G.incidenceSet z)).Adj a b ∧ y a = true ∧ y b = true) (Classical.propDecidable _)) ∧ D.size + G.degree z ≤ C.size ∧ ((∃ p q : Fin n, (G.deleteEdges (G.incidenceSet z)).Adj p q) → (∃ S : Finset (Fin n), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover (G.deleteEdges (G.incidenceSet z)) S ∧ ∀ T : Finset (Fin n), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G T → S.card < T.card) → D.size + G.degree z + 1 ≤ C.size))) := by
  exact PEqualNP.Outside.L_meta_3571.counterexample
