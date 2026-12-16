module

public import ConvexUnfolding.Nets.PropW.Symbolic

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# X1 depends on `N` only through the source shift of the vertex labels

**Proved** (`x1Of_relabel`, no hypotheses): for all reference data and every `N`,
`Ext.x1Of P Hh nu O N e = Ext.x1Of (P ∘ sh N) (Hh ∘ sh N) nu O 0 e`,
where `sh N = FixedGuardConstruction.sourceShift N` (labels `≥ 285` move by `N`). The layout of
`N` is the relabelled layout of `0` (`layoutOf_relabel`), the hinges are relabelled
(`selectedHinges_relabel`), and every rational quantity (layout points, gradients, the propagated
field, the source phases, the values, the triangles) is unchanged.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.X1W

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionC.HistoryPlan (mapLabels)

/-! ### The shift -/

theorem sh_zero (v : Nat) : sh 0 v=v := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> omega

theorem sh_small (N : Nat) {v : Nat} (h : v<285) : sh N v=v := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> omega

theorem sh_lt (N : Nat) {a b : Nat} : sh N a<sh N b ↔ a<b := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> split <;> omega

theorem sh_le (N : Nat) {a b : Nat} : sh N a≤sh N b ↔ a≤b := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> split <;> omega

theorem sh_inj (N : Nat) : ∀ a b, sh N a=sh N b → a=b := fun _ _ h => sh_eq.mp h

theorem sh_base (N : Nat) {i : Nat} : sh N i<901+N ↔ i<901 := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> omega

theorem sh_high (N : Nat) {i : Nat} (h : ¬i<901) : sh N i-(901+N)=i-901 := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> omega

theorem sh_app (N k : Nat) : sh N (901+k)=901+N+k := by
  simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift]; split <;> omega

theorem sh_min (N a b : Nat) : min (sh N a) (sh N b)=sh N (min a b) := by
  by_cases h : a≤b
  · rw [Nat.min_eq_left h,Nat.min_eq_left ((sh_le N).mpr h)]
  · have h' : b≤a := by omega
    rw [Nat.min_eq_right h',Nat.min_eq_right ((sh_le N).mpr h')]

theorem sh_max (N a b : Nat) : max (sh N a) (sh N b)=sh N (max a b) := by
  by_cases h : a≤b
  · rw [Nat.max_eq_right h,Nat.max_eq_right ((sh_le N).mpr h)]
  · have h' : b≤a := by omega
    rw [Nat.max_eq_left h',Nat.max_eq_left ((sh_le N).mpr h')]

abbrev shP (N : Nat) (p : Nat × Nat) : Nat × Nat := (sh N p.1, sh N p.2)

/-! ### Generic list facts -/

theorem lookup_map_inj (f : Nat → Nat) (hf : ∀ a b, f a=f b → a=b) (g : Nat → Nat) (v : Nat) :
    ∀ l : List (Nat × Nat), (l.map (fun p => (f p.1, g p.2))).lookup (f v)=(l.lookup v).map g
  | [] => rfl
  | (k,b)::l => by
    simp only [List.map_cons,List.lookup_cons]
    by_cases h : v=k
    · subst h; simp
    · have h' : f v≠f k := fun e => h (hf _ _ e)
      have e1 : (f v==f k)=false := by simp [h']
      have e2 : (v==k)=false := by simp [h]
      rw [e1,e2]
      exact lookup_map_inj f hf g v l

theorem eraseDups_map_inj (f : Nat → Nat) (hf : ∀ a b, f a=f b → a=b) :
    ∀ (n : Nat) (l : List Nat), l.length≤n → (l.map f).eraseDups=l.eraseDups.map f
  | 0, [], _ => rfl
  | 0, _::_, h => by simp at h
  | _+1, [], _ => rfl
  | n+1, a::l, h => by
    rw [List.map_cons,List.eraseDups_cons,List.eraseDups_cons,List.map_cons,List.filter_map]
    have hp : ((fun b => !b==f a) ∘ f)=(fun b => !b==a) := by
      funext b
      simp only [Function.comp]
      by_cases hb : b=a
      · subst hb; simp
      · have : f b≠f a := fun e => hb (hf _ _ e)
        rw [show (f b==f a)=false by simp [this],show (b==a)=false by simp [hb]]
    rw [hp,eraseDups_map_inj f hf n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))]

theorem find?_congr_mem {α : Type} (p q : α → Bool) : ∀ l : List α, (∀ a, a∈l → p a=q a) → l.find? p=l.find? q
  | [], _ => rfl
  | a::l, h => by
    rw [List.find?_cons,List.find?_cons,h a (by simp),find?_congr_mem p q l (fun b hb => h b (by simp [hb]))]

/-! ### `N`-independent combinatorics -/

theorem lowerParts_eq (N : Nat) (e : List Bool) : lowerParts N e=lowerParts 0 e := by
  unfold lowerParts; rw [selEdges_eq N e,selEdges_eq 0 e]

theorem partRim_eq (N : Nat) : partRim N=partRim 0 := by
  funext part
  unfold partRim
  rw [find?_congr_mem (fun a => part.contains (lowerRim N a)) (fun a => part.contains (lowerRim 0 a))
    (List.range 6) (fun a ha => by
      show part.contains (lowerRim N a)=part.contains (lowerRim 0 a)
      rw [lowerRim_eq N a (List.mem_range.mp ha),lowerRim_eq 0 a (List.mem_range.mp ha)])]

theorem structOK_eq (N : Nat) (e : List Bool) : structOK N e=structOK 0 e := by
  unfold structOK; rw [selEdges_eq N e,selEdges_eq 0 e]

theorem inBR_eq (N : Nat) (e : List Bool) : inBR N e=inBR 0 e := by
  funext q; unfold inBR; rw [selEdges_eq N e,selEdges_eq 0 e]

theorem rim_small : ∀ a, a<6 → (rimEdge a).1<285 ∧ (rimEdge a).2<285 := by decide

theorem partRim_small (part : List Nat) : (partRim 0 part).1<285 ∧ (partRim 0 part).2<285 := by
  unfold partRim
  apply rim_small
  cases h : (List.range 6).find? (fun a => part.contains (lowerRim 0 a)) with
  | none => decide
  | some a => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem mapLabels_zero : mapLabels (sh 0) (0,0,0)=(0,0,0) := rfl

theorem extFaces_eq (N : Nat) : extFaces N=(extFaces 0).map (mapLabels (sh N)) := by
  unfold extFaces
  rw [List.map_map]
  congr 1
  funext t
  simp only [Function.comp,mapLabels,sh_zero]

/-! ### The layout -/

def relL (N : Nat) (L : LayoutState) : LayoutState :=
  (L.1.map (fun p => (p.1, sh N p.2)), L.2.1.map (mapLabels (sh N)), L.2.2.map (List.map (shP N)))

theorem getD_mapLabels (N : Nat) (l : List Tri) (q : Nat) :
    (l.map (mapLabels (sh N))).getD q (0,0,0)=mapLabels (sh N) (l.getD q (0,0,0)) :=
  getD_map' (mapLabels (sh N)) l q (0,0,0)

theorem triList_mapLabels (N : Nat) (t : Tri) : triList (mapLabels (sh N) t)=(triList t).map (sh N) := rfl

theorem vertsOf_relabel (N : Nat) (orig : List Tri) (part : List Nat) :
    vertsOf (orig.map (mapLabels (sh N))) part=(vertsOf orig part).map (sh N) := by
  unfold vertsOf
  simp only [getD_mapLabels,triList_mapLabels]
  rw [← List.map_flatMap,← List.map_mergeSort (r:=fun x y => decide (x≤y)) (fun a _ b _ => by
    simp only [sh_le])]
  exact eraseDups_map_inj (sh N) (sh_inj N) _ _ (Nat.le_refl _)

theorem mapTri_relabel (N : Nat) (mp : List (Nat × Nat)) (t : Tri) :
    mapTri (mp.map (shP N)) (mapLabels (sh N) t)=mapLabels (sh N) (mapTri mp t) := by
  unfold mapTri mapLabels shP
  simp only [lookup_map_inj (sh N) (sh_inj N) (sh N),Option.getD_map]

theorem facesOf_relabel (N : Nat) (orig : List Tri) (part : List Nat) (mp : List (Nat × Nat)) (old : List Tri) :
    facesOf (orig.map (mapLabels (sh N))) part (mp.map (shP N)) (old.map (mapLabels (sh N)))=
      (facesOf orig part mp old).map (mapLabels (sh N)) := by
  unfold facesOf
  rw [List.length_map,List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp]
  by_cases h : part.contains q
  · simp only [h,ite_true,getD_mapLabels,mapTri_relabel]
  · simp only [h,Bool.false_eq_true,ite_false,getD_mapLabels]

def relAcc (N : Nat) (acc : List (Q2 × Nat) × List (Nat × Nat)) : List (Q2 × Nat) × List (Nat × Nat) :=
  (acc.1.map (fun p => (p.1, sh N p.2)), acc.2.map (shP N))

theorem stepR_relabel (P : Nat → Q2) (N : Nat) (o d : Q2) :
    ∀ (vs : List Nat) (acc : List (Q2 × Nat) × List (Nat × Nat)),
      (vs.map (sh N)).foldl (stepR P (901+N) o d) (relAcc N acc)=
        relAcc N (vs.foldl (stepR (fun v => P (sh N v)) 901 o d) acc)
  | [], _ => rfl
  | v::vs, acc => by
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,← stepR_relabel P N o d vs]
    congr 1
    unfold stepR relAcc
    have hl : (List.lookup (sh N v) (acc.2.map (shP N))).isSome=(acc.2.lookup v).isSome := by
      rw [show acc.2.map (shP N)=acc.2.map (fun p => (sh N p.1, sh N p.2)) from rfl,
        lookup_map_inj (sh N) (sh_inj N) (sh N),Option.isSome_map]
    simp only [hl]
    by_cases h : (acc.2.lookup v).isSome
    · simp only [h,ite_true]
    · simp only [h,Bool.false_eq_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.length_map,
        shP,sh_app]

theorem reflectPart_relabel (P : Nat → Q2) (N : Nat) (orig : List Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) (hr : pr.2.1<285 ∧ pr.2.2<285) :
    reflectPart P (901+N) (orig.map (mapLabels (sh N))) (relL N st) pr=
      relL N (reflectPart (fun v => P (sh N v)) 901 orig st pr) := by
  rw [reflectPart_staged,reflectPart_staged,vertsOf_relabel]
  have ha : sh N pr.2.1=pr.2.1 := sh_small N hr.1
  have hb : sh N pr.2.2=pr.2.2 := sh_small N hr.2
  have hacc : ((relL N st).1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])=
      relAcc N (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)]) := by
    simp only [relAcc,relL,List.map_cons,List.map_nil,shP,ha,hb]
  rw [hacc,stepR_relabel]
  simp only [ha,hb]
  unfold relL relAcc
  dsimp only
  rw [facesOf_relabel,List.map_append,List.map_cons,List.map_nil]

theorem layoutOf_relabel (P : Nat → Q2) (N : Nat) (e : List Bool) :
    layoutOf P N e=relL N (layoutOf (fun v => P (sh N v)) 0 e) := by
  unfold layoutOf
  dsimp only
  rw [lowerParts_eq N e,partRim_eq N,extFaces_eq N]
  have hsm : ∀ pr, pr∈(lowerParts 0 e).zip ((lowerParts 0 e).map (partRim 0)) → pr.2.1<285 ∧ pr.2.2<285 := by
    intro pr hpr
    obtain ⟨_,h2⟩ := List.of_mem_zip hpr
    obtain ⟨part,_,hp⟩ := List.mem_map.mp h2
    rw [← hp]; exact partRim_small part
  generalize (lowerParts 0 e).zip ((lowerParts 0 e).map (partRim 0))=prs at hsm
  generalize extFaces 0=ef
  have : ∀ (prs : List (List Nat × (Nat × Nat))) (st : LayoutState), (∀ pr, pr∈prs → pr.2.1<285 ∧ pr.2.2<285) →
      prs.foldl (reflectPart P (901+N) (ef.map (mapLabels (sh N)))) (relL N st)=
        relL N (prs.foldl (reflectPart (fun v => P (sh N v)) (901+0) ef) st) := by
    intro prs
    induction prs with
    | nil => intro st _; rfl
    | cons pr prs ih =>
      intro st h
      rw [List.foldl_cons,List.foldl_cons,reflectPart_relabel P N ef st pr (h pr (by simp)),
        ih _ (fun q hq => h q (by simp [hq]))]
  have h0 := this prs ([], ef, []) hsm
  exact h0

/-! ### Hinges -/

def relH (N : Nat) (h : Nat × Nat × (Nat × Nat)) : Nat × Nat × (Nat × Nat) := (h.1, h.2.1, shP N h.2.2)

theorem lexLe_relabel (N : Nat) (p q : Nat × Nat) : lexLe (shP N p) (shP N q)=lexLe p q := by
  unfold lexLe shP
  have e1 : decide (sh N p.1<sh N q.1)=decide (p.1<q.1) := decide_eq_decide.mpr (sh_lt N)
  have e2 : (sh N p.1==sh N q.1)=(p.1==q.1) := by
    by_cases h : p.1=q.1
    · rw [h]; simp
    · have : sh N p.1≠sh N q.1 := fun e => h (sh_inj N _ _ e)
      rw [show (sh N p.1==sh N q.1)=false by simp [this],show (p.1==q.1)=false by simp [h]]
  have e3 : decide (sh N p.2≤sh N q.2)=decide (p.2≤q.2) := decide_eq_decide.mpr (sh_le N)
  simp only [e1,e2,e3]

theorem selectedHinges_relabel (N : Nat) (e : List Bool) (L : LayoutState) :
    selectedHinges N e (relL N L)=(selectedHinges 0 e L).map (relH N) := by
  unfold selectedHinges
  rw [lowerParts_eq N e]
  rw [List.map_mergeSort (s:=fun p q => lexLe p.2.2 q.2.2) (fun a _ b _ => by
    simp only [relH]; exact (lexLe_relabel N a.2.2 b.2.2).symm),List.map_map]
  refine congrArg (fun l => List.mergeSort l (fun (p q : Nat × Nat × (Nat × Nat)) => lexLe p.2.2 q.2.2)) ?_
  apply List.map_congr_left
  intro x _
  simp only [Function.comp,relH,shiftPair,sh_zero]
  by_cases h : 561≤(I0 x).1 ∧ 561≤(I0 x).2
  · simp only [h,and_self,ite_true]
    have hmp : (relL N L).2.2.getD (partIdx (lowerParts 0 e) (I0 x).1) []=
        (L.2.2.getD (partIdx (lowerParts 0 e) (I0 x).1) []).map (shP N) :=
      getD_map' (List.map (shP N)) L.2.2 _ []
    rw [hmp]
    have hk : ∀ v, ((L.2.2.getD (partIdx (lowerParts 0 e) (I0 x).1) []).map (shP N)).lookup (sh N v)=
        ((L.2.2.getD (partIdx (lowerParts 0 e) (I0 x).1) []).lookup v).map (sh N) :=
      fun v => lookup_map_inj (sh N) (sh_inj N) (sh N) v _
    simp only [hk,Option.getD_map,sh_min,sh_max,shP]
  · simp only [h,ite_false,shP]

/-! ### Points, heights, faces -/

theorem lface_relabel (N : Nat) (L : LayoutState) (q : Nat) : lface (relL N L) q=mapLabels (sh N) (lface L q) :=
  getD_mapLabels N L.2.1 q

theorem lP_relabel (P : Nat → Q2) (N : Nat) (L : LayoutState) (i : Nat) :
    lP P N (relL N L) (sh N i)=lP (fun v => P (sh N v)) 0 L i := by
  unfold lP lpt relL
  by_cases h : i<901
  · rw [ite_eq_left ((sh_base N).mpr h),ite_eq_left (by omega)]
  · rw [ite_eq_right (fun h' => h ((sh_base N).mp h')),ite_eq_right (by omega),sh_high N h]
    have : (L.1.map (fun p : Q2 × Nat => (p.1, sh N p.2))).getD (i-901) ((0,0),0)=
        (fun p : Q2 × Nat => (p.1, sh N p.2)) (L.1.getD (i-901) ((0,0),0)) :=
      getD_map' (fun p : Q2 × Nat => (p.1, sh N p.2)) L.1 (i-901) ((0,0),0)
    show ((L.1.map (fun p : Q2 × Nat => (p.1, sh N p.2))).getD (i-901) ((0,0),0)).1=_
    rw [this]

theorem lorig_relabel (N : Nat) (L : LayoutState) (i : Nat) : lorig N (relL N L) (sh N i)=sh N (lorig 0 L i) := by
  unfold lorig relL
  by_cases h : i<901
  · rw [ite_eq_left ((sh_base N).mpr h),ite_eq_left (by omega)]
  · rw [ite_eq_right (fun h' => h ((sh_base N).mp h')),ite_eq_right (by omega),sh_high N h]
    have : (L.1.map (fun p : Q2 × Nat => (p.1, sh N p.2))).getD (i-901) ((0,0),0)=
        (fun p : Q2 × Nat => (p.1, sh N p.2)) (L.1.getD (i-901) ((0,0),0)) :=
      getD_map' (fun p : Q2 × Nat => (p.1, sh N p.2)) L.1 (i-901) ((0,0),0)
    show ((L.1.map (fun p : Q2 × Nat => (p.1, sh N p.2))).getD (i-901) ((0,0),0)).2=_
    rw [this]

section Rel
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)

theorem capG_relabel (q : Nat) : capG P Hh N (relL N L) q=capG (fun v => P (sh N v)) (fun v => Hh (sh N v)) 0 L q := by
  unfold capG
  rw [lface_relabel]
  show gradient (fun i => lP P N (relL N L) (sh N i)) (fun i => lH Hh N (relL N L) (sh N i)) (lface L q)=_
  congr 1
  · funext i; exact lP_relabel P N L i
  · funext i; unfold lH; rw [lorig_relabel]

theorem capS_relabel (q : Nat) (p : Q2) :
    capS P Hh N (relL N L) q p=capS (fun v => P (sh N v)) (fun v => Hh (sh N v)) 0 L q p := by
  unfold capS; rw [capG_relabel]

theorem fieldAt_relabel (q : Nat) (fld : Rat × Q2) :
    fieldAt P Hh N (relL N L) q fld=fieldAt (fun v => P (sh N v)) (fun v => Hh (sh N v)) 0 L q fld := by
  funext p; unfold fieldAt; rw [capS_relabel]

theorem adjOf_relabel (sel : List (Nat × Nat × (Nat × Nat))) (f : Nat) :
    adjOf (sel.map (relH N)) f=(adjOf sel f).map (fun g => (g.1, sh N g.2.1, sh N g.2.2)) := by
  unfold adjOf
  rw [List.filterMap_map,List.map_filterMap]
  apply filterMap_congr'
  intro h _
  simp only [Function.comp,relH,shP]
  by_cases h1 : h.1=f
  · simp [h1]
  · by_cases h2 : h.2.1=f
    · simp [h1,h2]
    · simp [h1,h2]

theorem propStep_relabel (sel : List (Nat × Nat × (Nat × Nat))) :
    propStep P Hh N (relL N L) (sel.map (relH N))=propStep (fun v => P (sh N v)) (fun v => Hh (sh N v)) 0 L sel := by
  funext st
  rw [propStep_staged,propStep_staged]
  cases st.2 with
  | nil => rfl
  | cons f rest =>
    simp only
    rw [adjOf_relabel,List.foldl_map,fieldAt_relabel]
    congr 1
    funext acc gab
    unfold innerR
    simp only [lP_relabel,capS_relabel]

theorem propagate_relabel (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) :
    propagate P Hh N (relL N L) (sel.map (relH N)) root=
      propagate (fun v => P (sh N v)) (fun v => Hh (sh N v)) 0 L sel root := by
  unfold propagate; rw [propStep_relabel]

theorem lP_small (i : Nat) (hi : i<285) : lP P N (relL N L) i=lP (fun v => P (sh N v)) 0 L i := by
  have := lP_relabel P N L i
  rw [sh_small N hi] at this
  exact this

theorem sourcePhases_congr (P1 P2 : Nat → Q2) (h0 : P1 0=P2 0) (h1 : P1 1=P2 1) (h2 : P1 2=P2 2)
    (s0 st m0x m0y mtx mty : Rat) : sourcePhases P1 s0 st m0x m0y mtx mty=sourcePhases P2 s0 st m0x m0y mtx mty := by
  unfold sourcePhases bary
  rw [h0,h1,h2]

variable (nu : Rat) (O : Q2) (sel : List (Nat × Nat × (Nat × Nat)))

theorem fieldR_relabel (q : Nat) :
    fieldR P Hh nu O N (relL N L) (sel.map (relH N)) q=
      fieldR (fun v => P (sh N v)) (fun v => Hh (sh N v)) nu O 0 L sel q := by
  unfold fieldR compsR phR
  simp only [propagate_relabel]
  rw [sourcePhases_congr _ _ (lP_small P N L 0 (by decide)) (lP_small P N L 1 (by decide))
    (lP_small P N L 2 (by decide))]
  cases h : List.find? (fun i => (((List.map (fun i => propagate (fun v => P (sh N v)) (fun v => Hh (sh N v)) 0 L sel
      (bridgesL.getD i 0)) [0,1,2]).getD i []).getD q none).isSome) [0,1,2] with
  | none => rfl
  | some i =>
    have hi : i<3 := by
      have := List.mem_of_find?_eq_some h
      simp at this; omega
    simp only [Option.map_some,capS_relabel,lP_small P N L i (by omega)]

theorem valueR_relabel (q k : Nat) :
    valueR P Hh nu O N (relL N L) (sel.map (relH N)) q k=
      valueR (fun v => P (sh N v)) (fun v => Hh (sh N v)) nu O 0 L sel q k := by
  unfold valueR
  rw [fieldR_relabel,fieldAt_relabel,lface_relabel,triList_mapLabels]
  have : ((triList (lface L q)).map (sh N)).getD k 0=sh N ((triList (lface L q)).getD k 0) :=
    getD_map' (sh N) _ k 0
  rw [this,lP_relabel]

theorem triR_relabel (q : Nat) : triR P N (relL N L) q=triR (fun v => P (sh N v)) 0 L q := by
  unfold triR
  rw [lface_relabel,triList_mapLabels,List.map_map]
  apply List.map_congr_left
  intro i _
  exact lP_relabel P N L i

end Rel

theorem x1Core_relabel (N : Nat) (sOK : Bool) (sel : List (Nat × Nat × (Nat × Nat))) (lf : Nat → Tri)
    (tri : Nat → List Q2) (fs : Nat → Bool) (value : Nat → Nat → Q2) (inB : Nat → Bool) :
    x1Core sOK (sel.map (relH N)) (fun q => mapLabels (sh N) (lf q)) tri fs value inB=x1Core sOK sel lf tri fs value inB := by
  unfold x1Core
  rw [List.all_map]
  congr 2
  apply congrArg (fun g => List.all sel g)
  funext h
  simp only [Function.comp,relH,shP,triList_mapLabels]
  show (([h.2.2.1, h.2.2.2].map (sh N)).all _)=_
  rw [List.all_map]
  apply congrArg (fun g => List.all [h.2.2.1, h.2.2.2] g)
  funext v
  simp only [Function.comp]
  rw [idxOf_map_inj (sh N) (sh_inj N),idxOf_map_inj (sh N) (sh_inj N)]

/-- **Relabelling**: X1 with `N` sources is X1 at `N = 0` on the shifted reference data. -/
theorem x1Of_relabel (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    x1Of P Hh nu O N e=x1Of (fun v => P (sh N v)) (fun v => Hh (sh N v)) nu O 0 e := by
  rw [x1Of_core,x1Of_core,layoutOf_relabel P N e,selectedHinges_relabel,structOK_eq N e,inBR_eq N e]
  have hlf : lface (relL N (layoutOf (fun v => P (sh N v)) 0 e))=
      fun q => mapLabels (sh N) (lface (layoutOf (fun v => P (sh N v)) 0 e) q) := by
    funext q; exact lface_relabel N _ q
  have htri : triR P N (relL N (layoutOf (fun v => P (sh N v)) 0 e))=triR (fun v => P (sh N v)) 0
      (layoutOf (fun v => P (sh N v)) 0 e) := by
    funext q; exact triR_relabel P N _ q
  have hfs : (fun q => (fieldR P Hh nu O N (relL N (layoutOf (fun v => P (sh N v)) 0 e))
      ((selectedHinges 0 e (layoutOf (fun v => P (sh N v)) 0 e)).map (relH N)) q).isSome)=
      (fun q => (fieldR (fun v => P (sh N v)) (fun v => Hh (sh N v)) nu O 0 (layoutOf (fun v => P (sh N v)) 0 e)
        (selectedHinges 0 e (layoutOf (fun v => P (sh N v)) 0 e)) q).isSome) := by
    funext q; rw [fieldR_relabel]
  have hval : valueR P Hh nu O N (relL N (layoutOf (fun v => P (sh N v)) 0 e))
      ((selectedHinges 0 e (layoutOf (fun v => P (sh N v)) 0 e)).map (relH N))=
      valueR (fun v => P (sh N v)) (fun v => Hh (sh N v)) nu O 0 (layoutOf (fun v => P (sh N v)) 0 e)
        (selectedHinges 0 e (layoutOf (fun v => P (sh N v)) 0 e)) := by
    funext q k; rw [valueR_relabel]
  rw [hlf,htri,hfs,hval,x1Core_relabel]

end ConvexUnfolding.SectionI.X1W
