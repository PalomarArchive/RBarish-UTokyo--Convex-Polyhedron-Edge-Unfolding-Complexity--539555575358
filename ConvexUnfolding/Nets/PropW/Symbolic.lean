module

public import ConvexUnfolding.Nets.PropW.Classify

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Test X1 as one Boolean expression per exterior state

`x1E PE HE nuE OE N e : BEx` is EXT's `Ext.x1Of` (`ConvexUnfolding.Nets.Exterior.CrossAssembly`) with every
rational replaced by an expression `Ex` over an environment: the combinatorial part
(`lowerParts`, `partRim`, `selectedHinges`, `adjOf`, the stack order of `propagate`, the
assemblies, the bridges) is computed exactly as in `x1Of`, from `(N, e)`; the rational part
(reflections of the lower trees, gradients, `S`, the propagated nominal field, the source phases,
`fields_at`, the counter-clockwise tests, the hinge identities, `classify_pair` and
`classify_first_order`) is built as syntax.

**Proved** (`x1E_eval`, no hypotheses): for all point/height/constant expressions and every
environment `env`,
`bev env (x1E PE HE nuE OE N e) = Ext.x1Of (ev2 env ∘ PE) (ev env ∘ HE) (ev env nuE) (ev2 env OE) N e`.

The staging lemmas `reflectPart_staged`, `propStep_staged`, `x1Of_core` restate EXT's
definitions with named pieces and are proved by `rfl`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.X1W

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

/-! ### Gradients, barycentric coordinates, source phases -/

def gradientE (P : Nat → Q2E) (H : Nat → Ex) (f : Tri) : Q2E :=
  let u := sub2E (P f.2.1) (P f.1)
  let v := sub2E (P f.2.2) (P f.1)
  let d := det2E u v
  let x := H f.2.1-H f.1
  let y := H f.2.2-H f.1
  ((x*v.2-y*u.2)/d, (u.1*y-v.1*x)/d)

def baryE (P : Nat → Q2E) (z : Q2E) : Ex × Ex × Ex :=
  let a := P 0
  let b := P 1
  let c := P 2
  let d := det2E (sub2E b a) (sub2E c a)
  (det2E (sub2E b z) (sub2E c z)/d, det2E (sub2E c z) (sub2E a z)/d, det2E (sub2E a z) (sub2E b z)/d)

def tri3E (t : Ex × Ex × Ex) (i : Nat) : Ex := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

def sourcePhasesE (P : Nat → Q2E) (s0 st m0x m0y mtx mty : Ex) : List (Ex × Q2E) :=
  let lam0 := baryE P (c0,c0)
  let lx := baryE P (.const 1,c0)
  let ly := baryE P (c0,.const 1)
  let ell := fun i => tri3E lam0 i*st+(tri3E lx i-tri3E lam0 i)*mtx+(tri3E ly i-tri3E lam0 i)*mty
  [(s0-ell 0, scale2E (.const (-1)) (J2E (sub2E (m0x, m0y) (scale2E (ell 0) (P 0))))),
   (ell 2, scale2E (-(ell 2)) (J2E (P 2))),
   (c0, (c0,c0))]

/-! ### Layout -/

abbrev LayoutE := List (Q2E × Nat) × List Tri × List (List (Nat × Nat))

def reflectPtE (o d p : Q2E) : Q2E :=
  let dd := sub2E p o
  add2E o (sub2E (scale2E (.const 2*dot2E dd d/dot2E d d) d) dd)

def vertsOf (orig : List Tri) (part : List Nat) : List Nat :=
  ((part.flatMap (fun q => triList (orig.getD q (0,0,0)))).mergeSort (fun x y => decide (x≤y))).eraseDups

def facesOf (orig : List Tri) (part : List Nat) (mp : List (Nat × Nat)) (old : List Tri) : List Tri :=
  (List.range old.length).map (fun q => if part.contains q then mapTri mp (orig.getD q (0,0,0)) else old.getD q (0,0,0))

def stepR (P : Nat → Q2) (nv : Nat) (o d : Q2) (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) :
    List (Q2 × Nat) × List (Nat × Nat) :=
  if (acc.2.lookup v).isSome then acc
  else (acc.1++[(reflectPt o d (P v), v)], acc.2++[(v, nv+acc.1.length)])

def stepE (P : Nat → Q2E) (nv : Nat) (o d : Q2E) (acc : List (Q2E × Nat) × List (Nat × Nat)) (v : Nat) :
    List (Q2E × Nat) × List (Nat × Nat) :=
  if (acc.2.lookup v).isSome then acc
  else (acc.1++[(reflectPtE o d (P v), v)], acc.2++[(v, nv+acc.1.length)])

theorem reflectPart_staged (P : Nat → Q2) (nv : Nat) (orig : List Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) : reflectPart P nv orig st pr=
    (((vertsOf orig pr.1).foldl (stepR P nv (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1))) (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])).1,
     facesOf orig pr.1 ((vertsOf orig pr.1).foldl (stepR P nv (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1)))
       (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])).2 st.2.1,
     st.2.2++[((vertsOf orig pr.1).foldl (stepR P nv (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1)))
       (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])).2]) := rfl

def reflectPartE (P : Nat → Q2E) (nv : Nat) (orig : List Tri) (st : LayoutE) (pr : List Nat × (Nat × Nat)) : LayoutE :=
  let res := (vertsOf orig pr.1).foldl (stepE P nv (P pr.2.1) (sub2E (P pr.2.2) (P pr.2.1)))
    (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])
  (res.1, facesOf orig pr.1 res.2 st.2.1, st.2.2++[res.2])

def layoutOfE (P : Nat → Q2E) (N : Nat) (e : List Bool) : LayoutE :=
  let parts := lowerParts N e
  (parts.zip (parts.map (partRim N))).foldl (reflectPartE P (901+N) (extFaces N)) ([], extFaces N, [])

def lPE (P : Nat → Q2E) (N : Nat) (L : LayoutE) (i : Nat) : Q2E :=
  if i<901+N then P i else (L.1.getD (i-(901+N)) (z2,0)).1
def lorigE (N : Nat) (L : LayoutE) (i : Nat) : Nat :=
  if i<901+N then i else (L.1.getD (i-(901+N)) (z2,0)).2
def lfaceE (L : LayoutE) (q : Nat) : Tri := L.2.1.getD q (0,0,0)

/-! ### Nominal field -/

section Field
variable (P : Nat → Q2E) (H : Nat → Ex) (N : Nat) (L : LayoutE)

def capGE (q : Nat) : Q2E := gradientE (lPE P N L) (fun i => H (lorigE N L i)) (lfaceE L q)
def capSE (q : Nat) (p : Q2E) : Q2E := scale2E (dot2E (capGE P H N L q) p/.const 2) (capGE P H N L q)
def fieldAtE (q : Nat) (fld : Ex × Q2E) (p : Q2E) : Q2E :=
  add2E (capSE P H N L q p) (add2E fld.2 (scale2E fld.1 (J2E p)))

def innerE (uf : Q2E → Q2E) (acc : List (Option (Ex × Q2E)) × List Nat) (gab : Nat × Nat × Nat) :
    List (Option (Ex × Q2E)) × List Nat :=
  let g := gab.1
  if (acc.1.getD g none).isSome then acc else
  let pa := lPE P N L gab.2.1
  let pb := lPE P N L gab.2.2
  let ed := sub2E pb pa
  let want := sub2E (sub2E (uf pb) (uf pa)) (capSE P H N L g ed)
  let om2 := dot2E want (J2E ed)/dot2E ed ed
  let tr2 := sub2E (sub2E (uf pa) (capSE P H N L g pa)) (scale2E om2 (J2E pa))
  (acc.1.set g (some (om2, tr2)), g::acc.2)

def propStepE (sel : List (Nat × Nat × (Nat × Nat))) (st : List (Option (Ex × Q2E)) × List Nat) :
    List (Option (Ex × Q2E)) × List Nat :=
  match st.2 with
  | [] => st
  | f::rest => (adjOf sel f).foldl (innerE P H N L (fieldAtE P H N L f ((st.1.getD f none).getD (c0,z2)))) (st.1, rest)

def propagateE (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) : List (Option (Ex × Q2E)) :=
  (iterN (propStepE P H N L sel) 1798 (((List.replicate 1797 none).set root (some (c0,z2))), [root])).1

end Field

section FieldR
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)

def innerR (uf : Q2 → Q2) (acc : List (Option (Rat × Q2)) × List Nat) (gab : Nat × Nat × Nat) :
    List (Option (Rat × Q2)) × List Nat :=
  let g := gab.1
  if (acc.1.getD g none).isSome then acc else
  let pa := lP P N L gab.2.1
  let pb := lP P N L gab.2.2
  let ed := sub2 pb pa
  let want := sub2 (sub2 (uf pb) (uf pa)) (capS P Hh N L g ed)
  let om2 := dot2 want (J2 ed)/dot2 ed ed
  let tr2 := sub2 (sub2 (uf pa) (capS P Hh N L g pa)) (scale2 om2 (J2 pa))
  (acc.1.set g (some (om2, tr2)), g::acc.2)

theorem propStep_staged (sel : List (Nat × Nat × (Nat × Nat))) (st : List (Option (Rat × Q2)) × List Nat) :
    propStep P Hh N L sel st=match st.2 with
      | [] => st
      | f::rest => (adjOf sel f).foldl (innerR P Hh N L (fieldAt P Hh N L f ((st.1.getD f none).getD (0,(0,0))))) (st.1, rest) := by
  unfold propStep
  cases st.2 <;> rfl

end FieldR

/-! ### Evaluation lemmas -/

section Eval
variable (env : List Rat)

def ev3 (t : Ex × Ex × Ex) : Rat × Rat × Rat := (ev env t.1, ev env t.2.1, ev env t.2.2)
def mapF (fld : Ex × Q2E) : Rat × Q2 := (ev env fld.1, ev2 env fld.2)
def mapL (st : LayoutE) : LayoutState := (st.1.map (fun p => (ev2 env p.1, p.2)), st.2.1, st.2.2)
def mapS (st : List (Option (Ex × Q2E)) × List Nat) : List (Option (Rat × Q2)) × List Nat :=
  (st.1.map (Option.map (mapF env)), st.2)

theorem gradientE_eval (P : Nat → Q2E) (H : Nat → Ex) (f : Tri) :
    ev2 env (gradientE P H f)=gradient (fun v => ev2 env (P v)) (fun v => ev env (H v)) f := rfl

theorem baryE_eval (P : Nat → Q2E) (z : Q2E) : ev3 env (baryE P z)=bary (fun v => ev2 env (P v)) (ev2 env z) := rfl

theorem tri3E_eval (t : Ex × Ex × Ex) (i : Nat) : ev env (tri3E t i)=tri3 (ev3 env t) i := by
  unfold tri3E tri3
  by_cases h0 : i=0
  · rw [ite_eq_left h0,ite_eq_left h0]; rfl
  · rw [ite_eq_right h0,ite_eq_right h0]
    by_cases h1 : i=1
    · rw [ite_eq_left h1,ite_eq_left h1]; rfl
    · rw [ite_eq_right h1,ite_eq_right h1]; rfl

theorem sourcePhasesE_eval (P : Nat → Q2E) (s0 st m0x m0y mtx mty : Ex) :
    (sourcePhasesE P s0 st m0x m0y mtx mty).map (mapF env)=
      sourcePhases (fun v => ev2 env (P v)) (ev env s0) (ev env st) (ev env m0x) (ev env m0y) (ev env mtx) (ev env mty) := by
  rfl

theorem stepE_eval (P : Nat → Q2E) (nv : Nat) (o d : Q2E) :
    ∀ (vs : List Nat) (acc : List (Q2E × Nat) × List (Nat × Nat)),
      (((vs.foldl (stepE P nv o d) acc).1.map (fun p => (ev2 env p.1, p.2))), (vs.foldl (stepE P nv o d) acc).2)=
        vs.foldl (stepR (fun v => ev2 env (P v)) nv (ev2 env o) (ev2 env d)) (acc.1.map (fun p => (ev2 env p.1, p.2)), acc.2)
  | [], _ => rfl
  | v::vs, acc => by
    rw [List.foldl_cons,List.foldl_cons,stepE_eval P nv o d vs]
    congr 1
    unfold stepE stepR
    by_cases h : (acc.2.lookup v).isSome
    · simp only [h,ite_true]
    · simp only [h,Bool.false_eq_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.length_map]
      rfl

theorem reflectPartE_eval (P : Nat → Q2E) (nv : Nat) (orig : List Tri) (st : LayoutE) (pr : List Nat × (Nat × Nat)) :
    mapL env (reflectPartE P nv orig st pr)=reflectPart (fun v => ev2 env (P v)) nv orig (mapL env st) pr := by
  rw [reflectPart_staged]
  have h := stepE_eval env P nv (P pr.2.1) (sub2E (P pr.2.2) (P pr.2.1)) (vertsOf orig pr.1)
    (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])
  simp only [ev2_sub2E] at h
  unfold reflectPartE mapL
  dsimp only
  rw [← h]

theorem layoutOfE_eval (P : Nat → Q2E) (N : Nat) (e : List Bool) :
    mapL env (layoutOfE P N e)=layoutOf (fun v => ev2 env (P v)) N e := by
  unfold layoutOfE layoutOf
  dsimp only
  generalize (lowerParts N e).zip ((lowerParts N e).map (partRim N))=prs
  generalize extFaces N=ef
  have : ∀ (prs : List (List Nat × (Nat × Nat))) (st : LayoutE),
      mapL env (prs.foldl (reflectPartE P (901+N) ef) st)=
        prs.foldl (reflectPart (fun v => ev2 env (P v)) (901+N) ef) (mapL env st) := by
    intro prs
    induction prs with
    | nil => intro st; rfl
    | cons pr prs ih =>
      intro st
      rw [List.foldl_cons,List.foldl_cons,ih,reflectPartE_eval]
  rw [this prs]
  simp only [mapL,List.map_nil]

theorem lPE_eval (P : Nat → Q2E) (N : Nat) (L : LayoutE) (i : Nat) :
    ev2 env (lPE P N L i)=lP (fun v => ev2 env (P v)) N (mapL env L) i := by
  unfold lPE lP lpt mapL
  by_cases h : i<901+N
  · simp only [h,ite_true]
  · simp only [h,ite_false]
    have : (L.1.map (fun p : Q2E × Nat => (ev2 env p.1, p.2))).getD (i-(901+N)) ((0,0),0)=
        (fun p : Q2E × Nat => (ev2 env p.1, p.2)) (L.1.getD (i-(901+N)) (z2,0)) :=
      getD_map' (fun p : Q2E × Nat => (ev2 env p.1, p.2)) L.1 (i-(901+N)) (z2,0)
    rw [this]

theorem lorigE_eval (N : Nat) (L : LayoutE) (i : Nat) : lorig N (mapL env L) i=lorigE N L i := by
  unfold lorigE lorig mapL
  by_cases h : i<901+N
  · simp only [h,ite_true]
  · simp only [h,ite_false]
    have : (L.1.map (fun p : Q2E × Nat => (ev2 env p.1, p.2))).getD (i-(901+N)) ((0,0),0)=
        (fun p : Q2E × Nat => (ev2 env p.1, p.2)) (L.1.getD (i-(901+N)) (z2,0)) :=
      getD_map' (fun p : Q2E × Nat => (ev2 env p.1, p.2)) L.1 (i-(901+N)) (z2,0)
    rw [this]

section FieldEval
variable (P : Nat → Q2E) (H : Nat → Ex) (N : Nat) (L : LayoutE)

theorem lP_fun : lP (fun v => ev2 env (P v)) N (mapL env L)=fun i => ev2 env (lPE P N L i) := by
  funext i; rw [lPE_eval]

theorem capGE_eval (q : Nat) : ev2 env (capGE P H N L q)=capG (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) q := by
  unfold capGE capG lH
  rw [gradientE_eval,lP_fun]
  simp only [lorigE_eval]
  rfl

theorem capSE_eval (q : Nat) (p : Q2E) :
    ev2 env (capSE P H N L q p)=capS (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) q (ev2 env p) := by
  unfold capSE capS
  rw [ev2_scale2E,ev_div,ev_dot2E,capGE_eval]
  rfl

theorem fieldAtE_eval (q : Nat) (fld : Ex × Q2E) (p : Q2E) :
    ev2 env (fieldAtE P H N L q fld p)=
      fieldAt (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) q (mapF env fld) (ev2 env p) := by
  unfold fieldAtE fieldAt
  rw [ev2_add2E,capSE_eval]
  rfl

theorem getD_opt_map (l : List (Option (Ex × Q2E))) (g : Nat) :
    (l.map (Option.map (mapF env))).getD g none=(l.getD g none).map (mapF env) :=
  getD_map' (Option.map (mapF env)) l g none

theorem innerE_eval (uf : Q2E → Q2E) (ufR : Q2 → Q2) (huf : ∀ p, ev2 env (uf p)=ufR (ev2 env p))
    (acc : List (Option (Ex × Q2E)) × List Nat) (gab : Nat × Nat × Nat) :
    mapS env (innerE P H N L uf acc gab)=
      innerR (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) ufR (mapS env acc) gab := by
  unfold innerE innerR mapS
  dsimp only
  rw [getD_opt_map,Option.isSome_map]
  by_cases h : (acc.1.getD gab.1 none).isSome
  · simp only [h,ite_true]
  · simp only [h,Bool.false_eq_true,ite_false,List.map_set,Option.map_some,mapF,
      ev2_sub2E,ev_dot2E,ev2_J2E,ev2_scale2E,ev_div,huf,capSE_eval,lPE_eval]
    try rfl

theorem propStepE_eval (sel : List (Nat × Nat × (Nat × Nat))) (st : List (Option (Ex × Q2E)) × List Nat) :
    mapS env (propStepE P H N L sel st)=
      propStep (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) sel (mapS env st) := by
  rw [propStep_staged]
  unfold propStepE
  cases hs : st.2 with
  | nil => simp only [mapS,hs]
  | cons f rest =>
    simp only [mapS,hs]
    have hfld : ((st.1.map (Option.map (mapF env))).getD f none).getD (0,(0,0))=
        mapF env ((st.1.getD f none).getD (c0,z2)) := by
      rw [getD_opt_map]
      cases st.1.getD f none <;> rfl
    rw [hfld]
    have : ∀ (l : List (Nat × Nat × Nat)) (acc : List (Option (Ex × Q2E)) × List Nat),
        mapS env (l.foldl (innerE P H N L (fieldAtE P H N L f ((st.1.getD f none).getD (c0,z2)))) acc)=
          l.foldl (innerR (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L)
            (fieldAt (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) f
              (mapF env ((st.1.getD f none).getD (c0,z2))))) (mapS env acc) := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons gab l ih =>
        intro acc
        rw [List.foldl_cons,List.foldl_cons,ih,innerE_eval]
        intro p; exact fieldAtE_eval env P H N L f _ p
    exact this _ (st.1, rest)

theorem iterN_eval {α β : Type} (m : α → β) (gE : α → α) (gR : β → β) (h : ∀ s, m (gE s)=gR (m s)) :
    ∀ (k : Nat) (s : α), m (iterN gE k s)=iterN gR k (m s)
  | 0, _ => rfl
  | k+1, s => by
    show m (iterN gE k (gE s))=iterN gR k (gR (m s))
    rw [iterN_eval m gE gR h k,h]

theorem propagateE_eval (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) :
    (propagateE P H N L sel root).map (Option.map (mapF env))=
      propagate (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) sel root := by
  unfold propagateE propagate
  have := iterN_eval (mapS env) (propStepE P H N L sel)
    (propStep (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env L) sel)
    (propStepE_eval env P H N L sel) 1798 (((List.replicate 1797 none).set root (some (c0,z2))), [root])
  have h2 : mapS env (((List.replicate 1797 none).set root (some (c0,z2))), [root])=
      (((List.replicate 1797 none).set root (some (0,(0,0)))), [root]) := by
    simp only [mapS,List.map_set,List.map_replicate,Option.map_none,Option.map_some]; rfl
  rw [h2] at this
  rw [← this]
  simp only [mapS]

end FieldEval
end Eval

/-! ### The X1 conjunction with named pieces -/

/-- The combinatorial assertions of `ExteriorLayout` (three trees, bridges in distinct trees). -/
def structOK (N : Nat) (e : List Bool) : Bool :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
  parts.length==3 &&
  (partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 1 0)) &&
  (partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 2 0)) &&
  (partIdx parts (bridges.getD 1 0)!=partIdx parts (bridges.getD 2 0))

def inBR (N : Nat) (e : List Bool) (q : Nat) : Bool :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
  partIdx parts q==partIdx parts (bridges.getD 0 0)

def bridgesL : List Nat := [0,1,2].map (fun c => (I0 (portIdx c)).1)

def x1Core (sOK : Bool) (sel : List (Nat × Nat × (Nat × Nat))) (lf : Nat → Tri) (tri : Nat → List Q2)
    (fsome : Nat → Bool) (value : Nat → Nat → Q2) (inB : Nat → Bool) : Bool :=
  sOK &&
  (List.range 1797).all (fun q => decide (0<det2 (sub2 ((tri q).getD 1 (0,0)) ((tri q).getD 0 (0,0)))
    (sub2 ((tri q).getD 2 (0,0)) ((tri q).getD 0 (0,0))))) &&
  (List.range 1797).all (fun q => fsome q) &&
  sel.all (fun h => [h.2.2.1, h.2.2.2].all (fun v =>
    value h.1 ((triList (lf h.1)).idxOf v)==value h.2.1 ((triList (lf h.2.1)).idxOf v))) &&
  (List.range 1797).all (fun f => inB f || (List.range 1797).all (fun g => !inB g ||
    acceptFirstOrder (classifyPair (tri f) (tri g))
      (fun r => det2 r.2.2 (sub2 (value g r.2.1) (value f r.1)))))

section Pieces
variable (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (L : LayoutState)
  (sel : List (Nat × Nat × (Nat × Nat)))

def compsR : List (List (Option (Rat × Q2))) :=
  [0,1,2].map (fun i => propagate P Hh N L sel (bridgesL.getD i 0))

def phR : List (Rat × Q2) :=
  sourcePhases (lP P N L) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)

def fieldR (q : Nat) : Option (Rat × Q2) :=
  ([0,1,2].find? (fun i => (((compsR P Hh N L sel).getD i []).getD q none).isSome)).map (fun i =>
    let fl := ((((compsR P Hh N L sel).getD i []).getD q none).getD (0,(0,0)))
    let phi := (phR P nu O N L).getD i (0,(0,0))
    let root := bridgesL.getD i 0
    let off := sub2 phi.2 (capS P Hh N L root (lP P N L i))
    (fl.1+phi.1, add2 fl.2 off))

def valueR (q k : Nat) : Q2 :=
  fieldAt P Hh N L q ((fieldR P Hh nu O N L sel q).getD (0,(0,0))) (lP P N L ((triList (lface L q)).getD k 0))

def triR (q : Nat) : List Q2 := (triList (lface L q)).map (lP P N L)

end Pieces

theorem x1Of_core (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    x1Of P Hh nu O N e=x1Core (structOK N e) (selectedHinges N e (layoutOf P N e))
    (lface (layoutOf P N e)) (triR P N (layoutOf P N e))
    (fun q => (fieldR P Hh nu O N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)) q).isSome)
    (valueR P Hh nu O N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))) (inBR N e) := rfl

theorem selectedHinges_skel (N : Nat) (e : List Bool) (L : LayoutState) :
    selectedHinges N e L=selectedHinges N e (([] : List (Q2 × Nat)), L.2.1, L.2.2) := by
  obtain ⟨a,b,c⟩ := L
  rfl

/-! ### The symbolic X1 -/

section Sym
variable (P : Nat → Q2E) (H : Nat → Ex) (nu : Ex) (O : Q2E) (N : Nat) (LE : LayoutE)
  (sel : List (Nat × Nat × (Nat × Nat)))

def selOf (e : List Bool) : List (Nat × Nat × (Nat × Nat)) :=
  selectedHinges N e (([] : List (Q2 × Nat)), LE.2.1, LE.2.2)

def compsE : List (List (Option (Ex × Q2E))) :=
  [0,1,2].map (fun i => propagateE P H N LE sel (bridgesL.getD i 0))

def phE : List (Ex × Q2E) :=
  sourcePhasesE (lPE P N LE) nu (.const 3*nu) (nu*O.1) (nu*O.2) (.const 3*nu*O.1) (.const 3*nu*O.2)

def fieldE (q : Nat) : Option (Ex × Q2E) :=
  ([0,1,2].find? (fun i => (((compsE P H N LE sel).getD i []).getD q none).isSome)).map (fun i =>
    let fl := ((((compsE P H N LE sel).getD i []).getD q none).getD (c0,z2))
    let phi := (phE P nu O N LE).getD i (c0,z2)
    let root := bridgesL.getD i 0
    let off := sub2E phi.2 (capSE P H N LE root (lPE P N LE i))
    (fl.1+phi.1, add2E fl.2 off))

def valueE (q k : Nat) : Q2E :=
  fieldAtE P H N LE q ((fieldE P H nu O N LE sel q).getD (c0,z2)) (lPE P N LE ((triList (lfaceE LE q)).getD k 0))

def triE (q : Nat) : List Q2E := (triList (lfaceE LE q)).map (lPE P N LE)

def x1CoreE (sOK : Bool) (sel : List (Nat × Nat × (Nat × Nat))) (lf : Nat → Tri) (tri : Nat → List Q2E)
    (fsome : Nat → Bool) (value : Nat → Nat → Q2E) (inB : Nat → Bool) : BEx :=
  .and (.and (.and (.and (.lit sOK)
    (allB (List.range 1797) (fun q => .lt c0 (det2E (sub2E ((tri q).getD 1 z2) ((tri q).getD 0 z2))
      (sub2E ((tri q).getD 2 z2) ((tri q).getD 0 z2))))))
    (.lit ((List.range 1797).all (fun q => fsome q))))
    (allB sel (fun h => allB [h.2.2.1, h.2.2.2] (fun v =>
      eq2B (value h.1 ((triList (lf h.1)).idxOf v)) (value h.2.1 ((triList (lf h.2.1)).idxOf v))))))
    (allB (List.range 1797) (fun f => .or (.lit (inB f)) (allB (List.range 1797) (fun g => .or (.lit (!inB g))
      (cpaE (tri f) (tri g) (value f) (value g))))))

/-- X1 on a given symbolic layout. -/
def x1OnE (e : List Bool) : BEx :=
  x1CoreE (structOK N e) (selOf N LE e) (lfaceE LE) (triE P N LE)
    (fun q => (fieldE P H nu O N LE (selOf N LE e) q).isSome) (valueE P H nu O N LE (selOf N LE e)) (inBR N e)

end Sym

/-- **Symbolic X1** for the exterior state `e` with `N` sources. -/
def x1E (P : Nat → Q2E) (H : Nat → Ex) (nu : Ex) (O : Q2E) (N : Nat) (e : List Bool) : BEx :=
  x1OnE P H nu O N (layoutOfE P N e) e

section Main
variable (env : List Rat)

theorem bev_x1CoreE (sOK : Bool) (sel : List (Nat × Nat × (Nat × Nat))) (lf : Nat → Tri)
    (tri : Nat → List Q2E) (fsome : Nat → Bool) (value : Nat → Nat → Q2E) (inB : Nat → Bool) :
    bev env (x1CoreE sOK sel lf tri fsome value inB)=
      x1Core sOK sel lf (fun q => (tri q).map (ev2 env)) fsome (fun q k => ev2 env (value q k)) inB := by
  unfold x1CoreE x1Core
  simp only [bev,bev_allB,ev2_getD,bev_eq2B,bev_cpaE]
  rfl

theorem x1OnE_eval (P : Nat → Q2E) (H : Nat → Ex) (nu : Ex) (O : Q2E) (N : Nat) (LE : LayoutE) (e : List Bool) :
    bev env (x1OnE P H nu O N LE e)=x1Core (structOK N e) (selectedHinges N e (mapL env LE))
      (lface (mapL env LE)) (triR (fun v => ev2 env (P v)) N (mapL env LE))
      (fun q => (fieldR (fun v => ev2 env (P v)) (fun v => ev env (H v)) (ev env nu) (ev2 env O) N (mapL env LE)
        (selectedHinges N e (mapL env LE)) q).isSome)
      (valueR (fun v => ev2 env (P v)) (fun v => ev env (H v)) (ev env nu) (ev2 env O) N (mapL env LE)
        (selectedHinges N e (mapL env LE))) (inBR N e) := by
  rw [x1OnE,bev_x1CoreE]
  have hsel : selectedHinges N e (mapL env LE)=selOf N LE e := by
    rw [selectedHinges_skel]; rfl
  have hlf : lface (mapL env LE)=lfaceE LE := rfl
  have hlp := lP_fun env P N LE
  rw [hsel,hlf]
  generalize selOf N LE e=sel
  have hcomps : compsR (fun v => ev2 env (P v)) (fun v => ev env (H v)) N (mapL env LE) sel=
      (compsE P H N LE sel).map (fun l => l.map (Option.map (mapF env))) := by
    unfold compsR compsE
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    rw [propagateE_eval]
  have hph : phR (fun v => ev2 env (P v)) (ev env nu) (ev2 env O) N (mapL env LE)=(phE P nu O N LE).map (mapF env) := by
    unfold phR phE
    rw [sourcePhasesE_eval,hlp]
    rfl
  have hfield : ∀ q, fieldR (fun v => ev2 env (P v)) (fun v => ev env (H v)) (ev env nu) (ev2 env O) N (mapL env LE) sel q=
      (fieldE P H nu O N LE sel q).map (mapF env) := by
    intro q
    unfold fieldR fieldE
    rw [hcomps,hph,Option.map_map]
    have hg : ∀ i, ((compsE P H N LE sel).map (fun l => l.map (Option.map (mapF env)))).getD i []=
        ((compsE P H N LE sel).getD i []).map (Option.map (mapF env)) :=
      fun i => getD_map' (fun l => l.map (Option.map (mapF env))) (compsE P H N LE sel) i []
    have hfind : ∀ i, (((((compsE P H N LE sel).map (fun l => l.map (Option.map (mapF env)))).getD i []).getD q none).isSome)=
        ((((compsE P H N LE sel).getD i []).getD q none).isSome) := by
      intro i
      rw [hg,getD_opt_map,Option.isSome_map]
    simp only [hfind]
    refine congrArg (fun f => Option.map f _) (funext fun i => ?_)
    simp only [Function.comp_def]
    rw [hg,getD_opt_map]
    have hphi : ((phE P nu O N LE).map (mapF env)).getD i (0,(0,0))=mapF env ((phE P nu O N LE).getD i (c0,z2)) :=
      getD_map' (mapF env) _ i (c0,z2)
    have hfl : (((((compsE P H N LE sel).getD i []).getD q none).map (mapF env))).getD (0,(0,0))=
        mapF env ((((compsE P H N LE sel).getD i []).getD q none).getD (c0,z2)) := by
      cases (((compsE P H N LE sel).getD i []).getD q none) <;> rfl
    rw [hphi,hfl,hlp,← capSE_eval]
    rfl
  have hfs : (fun q => (fieldR (fun v => ev2 env (P v)) (fun v => ev env (H v)) (ev env nu) (ev2 env O) N (mapL env LE) sel q).isSome)=
      (fun q => (fieldE P H nu O N LE sel q).isSome) := by
    funext q; rw [hfield,Option.isSome_map]
  have hval : valueR (fun v => ev2 env (P v)) (fun v => ev env (H v)) (ev env nu) (ev2 env O) N (mapL env LE) sel=
      fun q k => ev2 env (valueE P H nu O N LE sel q k) := by
    funext q k
    unfold valueR valueE
    rw [hfield,hlf,hlp,fieldAtE_eval]
    have : ((fieldE P H nu O N LE sel q).map (mapF env)).getD (0,(0,0))=mapF env ((fieldE P H nu O N LE sel q).getD (c0,z2)) := by
      cases fieldE P H nu O N LE sel q <;> rfl
    rw [this]
  have htri : triR (fun v => ev2 env (P v)) N (mapL env LE)=fun q => (triE P N LE q).map (ev2 env) := by
    funext q
    unfold triR triE
    rw [hlf,hlp,List.map_map]
    rfl
  rw [htri,hfs,hval]

theorem x1E_eval (P : Nat → Q2E) (H : Nat → Ex) (nu : Ex) (O : Q2E) (N : Nat) (e : List Bool) :
    bev env (x1E P H nu O N e)=x1Of (fun v => ev2 env (P v)) (fun v => ev env (H v)) (ev env nu) (ev2 env O) N e := by
  rw [x1Of_core,← layoutOfE_eval env P N e,x1E,x1OnE_eval]

end Main

end ConvexUnfolding.SectionI.X1W
