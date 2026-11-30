import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2

-- Credit: @IndigoDosSantos

open SimpleGraph
open scoped Classical

private theorem extendColours {X : Type} [DecidableEq X]
    {r : X → X → Prop} [DecidableRel r] (hsymm : ∀ {a b}, r a b → r b a)
    (hirr : ∀ a, ¬ r a a) {k : ℕ} {S : Finset X} {c : X → Fin k}
    (hc : ∀ a ∈ S, ∀ b ∈ S, r a b → c a ≠ c b)
    (x : X) (hcount : (S.filter (r x)).card < k) :
    ∃ d : X → Fin k, ∀ a ∈ insert x S, ∀ b ∈ insert x S, r a b → d a ≠ d b := by
  let used := (S.filter (r x)).image c
  have hused : used.card < k := Finset.card_image_le.trans_lt hcount
  obtain ⟨i, hi⟩ : ∃ i : Fin k, i ∉ used := by
    by_contra! h
    have he : used = Finset.univ := Finset.eq_univ_of_forall h
    simp [he] at hused
  have avoid (y : X) (hy : y ∈ S) (hxy : r x y) : i ≠ c y := by
    intro he
    apply hi
    rw [he]
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, rfl⟩
  refine ⟨Function.update c x i, ?_⟩
  intro a ha b hb hab
  by_cases hax : a = x
  · subst a
    have hbx : b ≠ x := by
      intro he
      subst b
      exact hirr x hab
    simpa [Function.update, hbx] using avoid b ((Finset.mem_insert.mp hb).resolve_left hbx) hab
  · by_cases hbx : b = x
    · subst b
      simpa [Function.update, hax] using
        (avoid a ((Finset.mem_insert.mp ha).resolve_left hax) (hsymm hab)).symm
    · simpa [Function.update, hax, hbx] using
        hc a ((Finset.mem_insert.mp ha).resolve_left hax)
          b ((Finset.mem_insert.mp hb).resolve_left hbx) hab

private def conflict {V : Type} (G : SimpleGraph V) :
    V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr e => v ∈ (e : Sym2 V)
  | .inr e, .inl v => v ∈ (e : Sym2 V)
  | .inr e, .inr f => e ≠ f ∧ ∃ w, w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)

private theorem conflict_symm {V : Type} (G : SimpleGraph V) :
    ∀ {a b}, conflict G a b → conflict G b a := by
  intro a b hab
  cases a <;> cases b
  · change G.Adj _ _ at hab ⊢
    exact hab.symm
  · exact hab
  · exact hab
  · exact ⟨hab.1.symm, hab.2.imp fun _ h => ⟨h.2, h.1⟩⟩

private theorem conflict_irrefl {V : Type} (G : SimpleGraph V) :
    ∀ a, ¬ conflict G a a := by
  rintro (v | e) h
  · change G.Adj v v at h
    exact G.ne_of_adj h rfl
  · exact h.1 rfl

private noncomputable def edgeItems {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (V ⊕ G.edgeSet) := by
  classical
  exact (Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 V)).map
    ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
private theorem inr_mem_edgeItems {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    Sum.inr e ∈ edgeItems G v ↔ v ∈ (e : Sym2 V) := by
  classical
  simp [edgeItems]

@[simp]
private theorem inl_not_mem_edgeItems {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    Sum.inl w ∉ edgeItems G v := by
  classical
  simp [edgeItems]

private theorem card_edgeItems {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (edgeItems G v).card = G.degree v := by
  classical
  let inc := Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 V)
  let coe : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have hInc : inc.map coe = G.incidenceFinset v := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, hfe⟩ := Finset.mem_map.mp he
      have hf' : v ∈ (f : Sym2 V) := (Finset.mem_filter.mp hf).2
      change (f : Sym2 V) = e at hfe
      have hm : e ∈ G.incidenceSet v := by
        change e ∈ G.edgeSet ∧ v ∈ e
        exact ⟨hfe ▸ f.property, hfe ▸ hf'⟩
      simpa only [SimpleGraph.incidenceFinset, Set.mem_toFinset] using hm
    · intro he
      have he' : e ∈ G.incidenceSet v := by
        simpa only [SimpleGraph.incidenceFinset, Set.mem_toFinset] using he
      change e ∈ G.edgeSet ∧ v ∈ e at he'
      exact Finset.mem_map.mpr ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
  calc
    (edgeItems G v).card = inc.card := by simp [edgeItems, inc]
    _ = (inc.map coe).card := (Finset.card_map _).symm
    _ = G.degree v := by rw [hInc, G.card_incidenceFinset_eq_degree]

private theorem edgeEndpoints {V : Type} {v : V} (e : Sym2 V) (hv : v ∈ e) :
    ∃ u : V, e = s(v, u) := by
  revert hv
  refine Sym2.ind ?_ e
  intro a b h
  rcases Sym2.mem_iff.mp h with h | h
  · subst a
    exact ⟨b, rfl⟩
  · subst b
    exact ⟨a, Sym2.eq_swap⟩

/-- While the low-degree vertex is uncoloured, a restored edge has at most D + 1 conflicts. -/
private theorem edgeBound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hBound : G.maxDegree ≤ D)
    (v : V) (hSmall : G.degree v ≤ 2) (e : G.edgeSet) (hv : v ∈ (e : Sym2 V))
    (S : Finset (V ⊕ G.edgeSet)) (hAbsent : Sum.inl v ∉ S) :
    (S.filter (conflict G (Sum.inr e))).card < D + 2 := by
  classical
  obtain ⟨u, he⟩ := edgeEndpoints (e : Sym2 V) hv
  have hu : u ∈ (e : Sym2 V) := he.symm ▸ Sym2.mem_mk_right v u
  let vEdges := (edgeItems G v).erase (Sum.inr e)
  let uEdges := (edgeItems G u).erase (Sum.inr e)
  let bad := insert (Sum.inl u) (vEdges ∪ uEdges)
  have hSubset : S.filter (conflict G (Sum.inr e)) ⊆ bad := by
    rintro (w | f) hw
    · have hS := (Finset.mem_filter.mp hw).1
      have hNot : w ≠ v := by
        intro h
        subst w
        exact hAbsent hS
      have hMem : w ∈ (e : Sym2 V) := (Finset.mem_filter.mp hw).2
      rw [he] at hMem
      have hwu := (Sym2.mem_iff.mp hMem).resolve_left hNot
      subst w
      exact Finset.mem_insert_self _ _
    · have h : e ≠ f ∧ ∃ w, w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V) :=
        (Finset.mem_filter.mp hw).2
      obtain ⟨hf, w, hwe, hwf⟩ := h
      rw [he] at hwe
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · simp [bad, vEdges, hf.symm, hwf]
      · simp [bad, uEdges, hf.symm, hwf]
  have hvCard : vEdges.card + 1 = G.degree v := by
    dsimp [vEdges]
    rw [Finset.card_erase_add_one ((inr_mem_edgeItems G v e).2 hv), card_edgeItems]
  have huCard : uEdges.card + 1 = G.degree u := by
    dsimp [uEdges]
    rw [Finset.card_erase_add_one ((inr_mem_edgeItems G u e).2 hu), card_edgeItems]
  calc
    (S.filter (conflict G (Sum.inr e))).card ≤ bad.card := Finset.card_le_card hSubset
    _ ≤ (vEdges ∪ uEdges).card + 1 := Finset.card_insert_le _ _
    _ ≤ (vEdges.card + uEdges.card) + 1 :=
      Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ < D + 2 := by
      have hDegree := (G.degree_le_maxDegree u).trans hBound
      omega

private theorem vertexBound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 6 ≤ D)
    (v : V) (hSmall : G.degree v ≤ 2) (S : Finset (V ⊕ G.edgeSet)) :
    (S.filter (conflict G (Sum.inl v))).card < D + 2 := by
  classical
  let neighbours : Finset (V ⊕ G.edgeSet) :=
    (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
  have hCard : neighbours.card = G.degree v := by
    simp [neighbours, G.card_neighborFinset_eq_degree]
  have hSubset : S.filter (conflict G (Sum.inl v)) ⊆ neighbours ∪ edgeItems G v := by
    rintro (w | e) hw
    · have h : G.Adj v w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, by simpa using h, rfl⟩)
    · have h : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp hw).2
      exact Finset.mem_union_right _ ((inr_mem_edgeItems G v e).2 h)
  calc
    (S.filter (conflict G (Sum.inl v))).card ≤ (neighbours ∪ edgeItems G v).card :=
      Finset.card_le_card hSubset
    _ ≤ neighbours.card + (edgeItems G v).card := Finset.card_union_le _ _
    _ < D + 2 := by rw [hCard, card_edgeItems]; omega

private abbrev ProperOn {X : Type} {k : ℕ} (r : X → X → Prop) (S : Finset X)
    (c : X → Fin k) : Prop := ∀ a ∈ S, ∀ b ∈ S, r a b → c a ≠ c b

private theorem restoreLowDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 6 ≤ D)
    (hBound : G.maxDegree ≤ D) (v : V) (hSmall : G.degree v ≤ 2)
    (c : V ⊕ (G.deleteIncidenceSet v).edgeSet → Fin (D + 2))
    (hc : ∀ a b, conflict (G.deleteIncidenceSet v) a b → c a ≠ c b) :
    ∃ d : V ⊕ G.edgeSet → Fin (D + 2), ∀ a b, conflict G a b → d a ≠ d b := by
  classical
  -- W excludes the vertex itself, E contains its incident edges and L is already coloured.
  let W := (Finset.univ : Finset (V ⊕ G.edgeSet)).erase (Sum.inl v)
  let E := edgeItems G v
  let L := W \ E
  let oldEdge (e : G.edgeSet) (he : v ∉ (e : Sym2 V)) : (G.deleteIncidenceSet v).edgeSet :=
    ⟨e.val, by
      rw [G.edgeSet_deleteIncidenceSet v]
      exact ⟨e.property, fun h => he h.2⟩⟩
  let lifted : V ⊕ G.edgeSet → Fin (D + 2) := Sum.elim (fun w => c (.inl w))
    (fun e => if he : v ∈ (e : Sym2 V) then 0 else c (.inr (oldEdge e he)))
  have outsideVertex (w : V) (hw : Sum.inl w ∈ L) : w ≠ v := by
    simpa [L, W, E] using hw
  have outsideEdge (e : G.edgeSet) (he : Sum.inr e ∈ L) : v ∉ (e : Sym2 V) := by
    intro h
    exact (Finset.mem_sdiff.mp he).2 ((inr_mem_edgeItems G v e).2 h)
  have hInitial : ProperOn (conflict G) L lifted := by
    rintro (a | e) ha (b | f) hb h
    · have hab : G.Adj a b := h
      have hSub : (G.deleteIncidenceSet v).Adj a b :=
        SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hab, outsideVertex a ha, outsideVertex b hb⟩
      exact hc (.inl a) (.inl b) hSub
    · have hf := outsideEdge f hb
      have hs : conflict (G.deleteIncidenceSet v) (.inl a) (.inr (oldEdge f hf)) := h
      simpa [lifted, hf] using hc _ _ hs
    · have he := outsideEdge e ha
      have hs : conflict (G.deleteIncidenceSet v) (.inr (oldEdge e he)) (.inl b) := h
      simpa [lifted, he] using hc _ _ hs
    · obtain ⟨hne, w, hwe, hwf⟩ := h
      have he := outsideEdge e ha
      have hf := outsideEdge f hb
      have hne' : oldEdge e he ≠ oldEdge f hf := by
        intro hh
        apply hne
        apply Subtype.ext
        exact congrArg (fun t : (G.deleteIncidenceSet v).edgeSet => t.val) hh
      have hs : conflict (G.deleteIncidenceSet v) (.inr (oldEdge e he)) (.inr (oldEdge f hf)) :=
        ⟨hne', w, hwe, hwf⟩
      simpa [lifted, he, hf] using hc _ _ hs
  have hFill : ∀ T : Finset (V ⊕ G.edgeSet), T ⊆ E →
      ∃ d : V ⊕ G.edgeSet → Fin (D + 2), ProperOn (conflict G) (L ∪ T) d := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨lifted, by simpa only [Finset.union_empty] using hInitial⟩
    | insert x T hx ih =>
        intro hTE
        have hxE := hTE (Finset.mem_insert_self x T)
        have hT : T ⊆ E := fun _ hy => hTE (Finset.mem_insert_of_mem hy)
        obtain ⟨p, hp⟩ := ih hT
        have hAbsent : Sum.inl v ∉ L ∪ T := by
          intro hMem
          rcases Finset.mem_union.mp hMem with hL | hMemT
          · simp [L, W] at hL
          · exact inl_not_mem_edgeItems G v v (hT hMemT)
        cases x with
        | inl u => exact (inl_not_mem_edgeItems G v u hxE).elim
        | inr e =>
            have hve := (inr_mem_edgeItems G v e).mp hxE
            simpa only [Finset.union_insert] using
              extendColours (r := conflict G) (conflict_symm G) (conflict_irrefl G) hp (Sum.inr e)
                (edgeBound G hBound v hSmall e hve (L ∪ T) hAbsent)
  have hEW : E ⊆ W := by
    rintro (w | e) hx
    · exact (inl_not_mem_edgeItems G v w hx).elim
    · simp [W]
  have hLW : L ∪ E = W := by
    ext x
    by_cases h : x ∈ E
    · have hx := hEW h
      simp [L, h, hx]
    · simp [L, h]
  obtain ⟨p, hp⟩ := hFill E (fun _ h => h)
  rw [hLW] at hp
  obtain ⟨d, hd⟩ := extendColours (r := conflict G) (conflict_symm G) (conflict_irrefl G) hp (Sum.inl v)
    (vertexBound G hD v hSmall W)
  have hAll : insert (Sum.inl v) W = Finset.univ := by simp [W]
  rw [hAll] at hd
  exact ⟨d, fun a b h => hd a (Finset.mem_univ _) b (Finset.mem_univ _) h⟩

private theorem conflict_total_iff {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V ⊕ G.edgeSet → Fin k) :
    (∀ a b, conflict G a b → c a ≠ c b) ↔ G.IsTotalColoring c := by
  constructor
  · intro h
    exact ⟨fun u v huv => h (.inl u) (.inl v) huv,
      fun e f hne hinc => h (.inr e) (.inr f) ⟨hne, hinc⟩,
      fun v e hv => h (.inl v) (.inr e) hv⟩
  · intro h a b hab
    cases a <;> cases b
    · exact h.1 _ _ hab
    · exact h.2.2 _ _ hab
    · exact (h.2.2 _ _ hab).symm
    · exact h.2.1 _ _ hab.1 hab.2

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2.H1 := by
  intro V _ _ G _ D v hD hBound _ hSmall hPalette
  let K := G.deleteIncidenceSet v
  have hLeast : K.TotalColorable K.totalChromaticNumber :=
    Nat.sInf_mem (s := {n : ℕ | K.TotalColorable n})
      ⟨_, K.totalColorable_card_add_card⟩
  obtain ⟨c, hc⟩ := hLeast
  let cFixed : V ⊕ K.edgeSet → Fin (D + 2) := fun x => (c x).castLE hPalette
  have hProper : ∀ a b, conflict K a b → cFixed a ≠ cFixed b := by
    intro a b h he
    exact (conflict_total_iff K c).mpr hc a b h (Fin.castLE_injective hPalette he)
  obtain ⟨d, hd⟩ := restoreLowDegree G hD hBound v hSmall cFixed hProper
  exact Nat.sInf_le ⟨d, (conflict_total_iff G d).mp hd⟩
