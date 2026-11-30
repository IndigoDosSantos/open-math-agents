import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1

-- Original proof by @luciusacarr, PR 26724.
-- Count vertex and edge conflicts directly on the two sides of the disjoint sum.

namespace OMA.TotalH2

open SimpleGraph Finset

private theorem greedyOn {X : Type} [Fintype X] [DecidableEq X]
    (r : X → X → Prop) [DecidableRel r] (hs : ∀ {a b}, r a b → r b a)
    (hr : ∀ a, ¬ r a a) (k : ℕ) (hk : ∀ a, (univ.filter (r a)).card ≤ k) :
    ∀ s : Finset X, ∃ f : X → Fin (k + 1), ∀ u ∈ s, ∀ v ∈ s, r u v → f u ≠ f v := by
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih
    let used := (s.filter (r a)).image f
    have hsub : s.filter (r a) ⊆ univ.filter (r a) := filter_subset_filter _ (subset_univ _)
    have hUsed : used.card ≤ k := card_image_le.trans ((card_le_card hsub).trans (hk a))
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := used) (t := univ)
      (by simpa using Nat.lt_succ_of_le hUsed)
    refine ⟨Function.update f a c, ?_⟩
    have avoid (v : X) (hv : v ∈ s) (hav : r a v) : c ≠ f v := by
      intro he
      exact hc (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hav⟩, he.symm⟩)
    have hne (v : X) (hv : v ∈ s) : v ≠ a := fun h => ha (h ▸ hv)
    intro u hu v hv huv
    rw [mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (hr _ huv).elim
    · rw [Function.update_self, Function.update_of_ne (hne v hv)]
      exact avoid v hv huv
    · rw [Function.update_of_ne (hne u hu), Function.update_self]
      exact (avoid u hu (hs huv)).symm
    · rw [Function.update_of_ne (hne u hu), Function.update_of_ne (hne v hv)]
      exact hf u hu v hv huv

/-- A finite graph with degrees bounded by k admits a greedy (k + 1)-colouring. -/
theorem greedy {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]
    (k : ℕ) (hk : ∀ x, H.degree x ≤ k) :
    ∀ s : Finset X, ∃ f : X → Fin (k + 1), ∀ u ∈ s, ∀ v ∈ s, H.Adj u v → f u ≠ f v := by
  apply greedyOn H.Adj (fun h => h.symm) (fun x h => H.ne_of_adj h rfl) k
  intro x
  have he : univ.filter (H.Adj x) = H.neighborFinset x := by ext; simp
  rw [he, H.card_neighborFinset_eq_degree]
  exact hk x

variable {V : Type} (G : SimpleGraph V)

/-- The conflict relation of total colourings. -/
def conflict : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inr e, Sum.inr f => e ≠ f ∧ ∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)
  | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
  | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)

private theorem conflict_symm : ∀ {x y}, conflict G x y → conflict G y x := by
  intro x y h
  cases x <;> cases y
  · exact (show G.Adj _ _ from h).symm
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.imp fun _ hw => ⟨hw.2, hw.1⟩⟩

private theorem conflict_irrefl : ∀ x, ¬ conflict G x x := by
  rintro (v | e) h
  · exact G.ne_of_adj (show G.Adj v v from h) rfl
  · exact h.1 rfl

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem incident_card (v : V) :
    (univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card ≤ G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  apply card_le_card_of_injOn Subtype.val
  · intro e he
    simp only [coe_filter, mem_univ, true_and] at he
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset]
    exact ⟨e.2, he⟩
  · intro a _ b _ h
    exact Subtype.ext h

theorem incident_card_erase (v : V) (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)) :
    (univ.filter (fun f : G.edgeSet => f ≠ e ∧ v ∈ (f : Sym2 V))).card + 1 ≤ G.degree v := by
  let s := univ.filter (fun f : G.edgeSet => v ∈ (f : Sym2 V))
  have he : univ.filter (fun f : G.edgeSet => f ≠ e ∧ v ∈ (f : Sym2 V)) = s.erase e := by
    ext f
    simp [s]
  rw [he, card_erase_add_one (by simp [s, hv])]
  exact incident_card G v

private theorem card_filter_sum {A B : Type} [Fintype A] [Fintype B]
    (p : A ⊕ B → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun x => p (Sum.inl x)).card +
      (univ.filter fun y => p (Sum.inr y)).card := by
  have he : univ.filter p = (univ.filter fun x => p (Sum.inl x)).disjSum
      (univ.filter fun y => p (Sum.inr y)) := by
    ext x
    cases x <;> simp
  rw [he, card_disjSum]

theorem total_le : G.totalChromaticNumber ≤ 2 * G.maxDegree + 1 := by
  classical
  have hCount (x : V ⊕ G.edgeSet) : (univ.filter (conflict G x)).card ≤ 2 * G.maxDegree := by
    rw [card_filter_sum]
    rcases x with v | e
    · have he : (univ.filter fun w : V => conflict G (.inl v) (.inl w)) = G.neighborFinset v := by
        ext w
        rw [mem_filter, mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
      have hEdges : (univ.filter fun f : G.edgeSet => conflict G (.inl v) (.inr f)) =
          univ.filter (fun f : G.edgeSet => v ∈ (f : Sym2 V)) := by
        ext f
        exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
      rw [he, hEdges, G.card_neighborFinset_eq_degree]
      have := incident_card G v
      have := G.degree_le_maxDegree v
      omega
    · obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (e : Sym2 V)
      have he : (e : Sym2 V) = s(a, b) := hab.symm
      have hV : (univ.filter fun w : V => conflict G (.inr e) (.inl w)).card ≤ 2 :=
        (card_le_card (t := {a, b}) fun w hw => by
          simpa [conflict, he, Sym2.mem_iff] using hw).trans card_le_two
      let ea := univ.filter (fun f : G.edgeSet => f ≠ e ∧ a ∈ (f : Sym2 V))
      let eb := univ.filter (fun f : G.edgeSet => f ≠ e ∧ b ∈ (f : Sym2 V))
      have hE : (univ.filter fun f : G.edgeSet => conflict G (.inr e) (.inr f)).card ≤
          ea.card + eb.card := by
        refine (card_le_card (t := ea ∪ eb) ?_).trans (card_union_le _ _)
        intro f hf
        obtain ⟨hne, w, hwe, hwf⟩ := (mem_filter.mp hf).2
        rw [he, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact mem_union_left _ (by simp [ea, hne.symm, hwf])
        · exact mem_union_right _ (by simp [eb, hne.symm, hwf])
      have ha : ea.card + 1 ≤ G.degree a :=
        incident_card_erase G a e (he.symm ▸ Sym2.mem_mk_left a b)
      have hb : eb.card + 1 ≤ G.degree b :=
        incident_card_erase G b e (he.symm ▸ Sym2.mem_mk_right a b)
      have hda := G.degree_le_maxDegree a
      have hdb := G.degree_le_maxDegree b
      omega
  obtain ⟨f, hf⟩ := greedyOn (conflict G) (conflict_symm G) (conflict_irrefl G) _ hCount univ
  have good (a b) (h : conflict G a b) := hf a (mem_univ _) b (mem_univ _) h
  exact Nat.sInf_le ⟨f, fun u v h => good (.inl u) (.inl v) h,
    fun e f hne h => good (.inr e) (.inr f) ⟨hne, h⟩, fun v e h => good (.inl v) (.inr e) h⟩

end OMA.TotalH2

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1.H2 := by
  intro V _ _ G _
  exact OMA.TotalH2.total_le G
