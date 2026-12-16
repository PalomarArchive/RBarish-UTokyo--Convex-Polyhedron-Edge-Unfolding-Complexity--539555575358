module

public import ConvexUnfolding.Nets.Heights.Localise
public import ConvexUnfolding.Nets.Fibers.CurvHelperTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The localised curvature coefficients `a_{z,j} = κ_z(r_j)` on the upper stars, and the adapter to FIB

Module `ConvexUnfolding.Nets.Heights.LocaliseValues`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved (no hypotheses beyond those displayed; `P` any points with `P v = fpPt v` for `v < 285`):

* **`starCurv_resp_value`**: for every upper star vertex `z ∈ starVerts` and birth `j < 136`,
  `starCurv P (ustar z) (reliefResponse j) = Fib.CHT.aTab z j`, i.e. AMB Lemma 6.2(1):
  `invC_j = dx²/(2|ldet_j| β0β1β2)` at `z = z_j`, `−β_{j,k} invC_j` at the `k`-th parent, `0` elsewhere.
  Off `{z_j} ∪ parents(j)` this is `starCurv_resp_local`; on it, a kernel check (`vals_ok0 … 6`)
  evaluates the curvature from the three sub-region gradients of the hat function (computed from the
  footprint table only, never from `reliefResponse`), after `face_grad` identifies the gradient of
  `r_j` on every star face with the gradient of its sub-region (or `0` off the support).
* **Adapter for FIB5a:** `localised_ustar`: `Fib.CHT.Localised P (ustar z) z j` for every active helper
  `z` of guards 0, 1 and `j < 136`; and **`curv_helper_pos_ustar`**: FIB5a's `curv_helper_pos` on the
  star `ustar z` **without** its premises (i) (flatness) and (iii) (localisation). Premise (i) of
  `curv_helper_pos` (`hB`: one of `r_i`, `r_j` flat) is false at a helper that is a parent of two
  births; `curv_helper_pos_ustar` uses `starCurv_ustar` (no cross terms by the pair test) instead.

Not covered: guard 2 (`Fib.CG2.Localised2`, plan births 136–203, not in `activeBirths`), and the
boundary vertices `0,1,2,3,4,5,6,8` (none is a helper of guards 0, 1).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.FixedSupport

/-! ## 1. The sub-region gradients of the hat function, from the footprint table -/

/-- Footprint points from the two-level table (`= fpPt` below 901, `fpQ_eq`). -/
def fpQ (w : Nat) : Q2 := (((fpLook w).1 : Rat)/(Cert.glob.dx : Rat), ((fpLook w).2 : Rat)/(Cert.glob.dx : Rat))

theorem fpQ_eq (w : Nat) (hw : w<901) : fpPt w=fpQ w := fpPt_look w hw

/-- The indicator of the vertex of birth `j`. -/
def hatInd (j : Nat) : Nat → Rat := fun v => if v=(bsk j).1 then 1 else 0

/-- The gradient of the hat of birth `j` on sub-region `m` (from its seed triangle). -/
def gseed (j m : Nat) : Q2 := gradient fpQ (hatInd j) (subSeeds j m)

/-- The gradient assigned to a face: `0` off the support, else that of its first sub-region. -/
def gAssign (j : Nat) (f : Nat × Nat × Nat) : Q2 :=
  if noneInM f (spM.getD j 0) then (0,0)
  else if allInM f ((subM.getD j []).getD 0 0) then gseed j 0
  else if allInM f ((subM.getD j []).getD 1 0) then gseed j 1
  else gseed j 2

def classOK (j : Nat) (f : Nat × Nat × Nat) : Bool :=
  noneInM f (spM.getD j 0) || allInM f ((subM.getD j []).getD 0 0) || allInM f ((subM.getD j []).getD 1 0) ||
  allInM f ((subM.getD j []).getD 2 0)

def kapA (j : Nat) (st : List (Nat × Nat × Nat)) : Rat :=
  qsum ((cycPairs st).map (fun p => det2 (gAssign j p.1) (gAssign j p.2)))/2

/-- The value check at the four birth labels of `j` that have an upper star. -/
def valAt (j : Nat) : Bool :=
  !inM (spM.getD j 0) (bsk j).2.1 && !inM (spM.getD j 0) (bsk j).2.2.1 && !inM (spM.getD j 0) (bsk j).2.2.2 &&
  [(bsk j).1, (bsk j).2.1, (bsk j).2.2.1, (bsk j).2.2.2].all (fun w =>
    match starTab.lookup w with
    | none => true
    | some st => st.all (classOK j) && decide (kapA j st=Fib.CHT.aTab w j))

def valChk (a n : Nat) : Bool := (List.range' a n).all valAt

theorem vals_ok0 : valChk 0 20=true := by decide +kernel
theorem vals_ok1 : valChk 20 20=true := by decide +kernel
theorem vals_ok2 : valChk 40 20=true := by decide +kernel
theorem vals_ok3 : valChk 60 20=true := by decide +kernel
theorem vals_ok4 : valChk 80 20=true := by decide +kernel
theorem vals_ok5 : valChk 100 20=true := by decide +kernel
theorem vals_ok6 : valChk 120 16=true := by decide +kernel

theorem val_at (j : Nat) (hj : j<136) : valAt j=true := by
  have key : ∀ a n, valChk a n=true → a≤j → j<a+n → valAt j=true := by
    intro a n h h1 h2
    exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1,h2⟩)
  rcases range'_chunk j hj with h|h|h|h|h|h|h
  · exact key _ _ vals_ok0 h.1 h.2
  · exact key _ _ vals_ok1 h.1 h.2
  · exact key _ _ vals_ok2 h.1 h.2
  · exact key _ _ vals_ok3 h.1 h.2
  · exact key _ _ vals_ok4 h.1 h.2
  · exact key _ _ vals_ok5 h.1 h.2
  · exact key _ _ vals_ok6 h.1 h.2

/-! ## 2. The gradient of `r_j` on a star face -/

theorem gradient_congr (P P' : Nat → Q2) (H H' : Nat → Rat) (f : Nat × Nat × Nat)
    (p0 : P f.1=P' f.1) (p1 : P f.2.1=P' f.2.1) (p2 : P f.2.2=P' f.2.2)
    (h0 : H f.1=H' f.1) (h1 : H f.2.1=H' f.2.1) (h2 : H f.2.2=H' f.2.2) : gradient P H f=gradient P' H' f := by
  rw [gradient_def',gradient_def',p0,p1,p2,h0,h1,h2]

theorem chainAcc_mono : ∀ (K : List Nat) (acc v : Nat), inM acc v=true → inM (chainAcc acc K) v=true
  | [], _, _, h => h
  | k::K, acc, v, h => by
    rw [chainAcc_cons']
    apply chainAcc_mono K
    rw [inM_or,h]; rfl

theorem seeds_in_sub (j m : Nat) (hj : j<136) (hm : m<3) (v : Nat)
    (hv : v=(subSeeds j m).1 ∨ v=(subSeeds j m).2.1 ∨ v=(subSeeds j m).2.2) :
    inM ((subM.getD j []).getD m 0) v=true := by
  have hr := (region_at j hj).2 m hm
  unfold subOK at hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
  rw [←hr.2]
  exact chainAcc_mono _ _ _ ((inM_fm _ v).mpr hv)

theorem resp_self (j : Nat) (hj : j<136) (hp : valAt j=true) :
    reliefResponse j (bsk j).1=1 ∧ reliefResponse j (bsk j).2.1=0 ∧ reliefResponse j (bsk j).2.2.1=0 ∧
      reliefResponse j (bsk j).2.2.2=0 := by
  unfold valAt at hp
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,_⟩ := hp
  have r0 := reliefResponse_off j hj _ h0
  have r1 := reliefResponse_off j hj _ h1
  have r2 := reliefResponse_off j hj _ h2
  refine ⟨?_,r0,r1,r2⟩
  have hj' : j<activeBirths.length := by rw [activeBirths_length]; exact hj
  have := reliefResponse_birth j j hj'
  rw [bsk_eq j hj'] at r0 r1 r2 ⊢
  change reliefResponse j activeBirths[j].1=1
  rw [this]
  change reliefResponse j activeBirths[j].2.1.1=0 at r0
  change reliefResponse j activeBirths[j].2.1.2.1=0 at r1
  change reliefResponse j activeBirths[j].2.1.2.2=0 at r2
  have hjj : (if j=j then (1:Rat) else 0)=1 := by simp
  rw [r0,r1,r2,hjj]; grind

theorem resp_eq_hat (j : Nat) (hj : j<136) (hv : valAt j=true) (q : Nat)
    (hq : q=(bsk j).1 ∨ q=(bsk j).2.1 ∨ q=(bsk j).2.2.1 ∨ q=(bsk j).2.2.2) : reliefResponse j q=hatInd j q := by
  obtain ⟨s0,s1,s2,s3⟩ := resp_self j hj hv
  unfold hatInd
  split
  · rename_i h; rw [h]; exact s0
  · rename_i hne
    rcases hq with h|h|h|h
    · exact absurd h hne
    · rw [h]; exact s1
    · rw [h]; exact s2
    · rw [h]; exact s3

theorem subSeeds_mem (j m v : Nat) (hv : v=(subSeeds j m).1 ∨ v=(subSeeds j m).2.1 ∨ v=(subSeeds j m).2.2) :
    v=(bsk j).1 ∨ v=(bsk j).2.1 ∨ v=(bsk j).2.2.1 ∨ v=(bsk j).2.2.2 := by
  unfold subSeeds at hv
  split at hv
  · dsimp only at hv; omega
  · split at hv <;> (dsimp only at hv; omega)

/-- The gradient of `r_j` on any star face in sub-region `m` is `gseed j m`. -/
theorem grad_sub (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (j m : Nat) (hj : j<136) (hm : m<3)
    (hv : valAt j=true) (f : Nat × Nat × Nat) (hnd : Nondeg P f) (hf : allInM f ((subM.getD j []).getD m 0)=true) :
    gradient P (reliefResponse j) f=gseed j m := by
  obtain ⟨α,g,hag⟩ := subM_affine P hP reliefZero (reliefUnit j 1) j m hj hm
    (fun k hk => by unfold reliefUnit; simp only [show k≠j by omega,↓reduceIte])
  have e1 : gradient P (reliefResponse j) f=g := gradient_affine P _ f hnd α g
    (hag _ (allInM_spec f _ hf _ (Or.inl rfl))) (hag _ (allInM_spec f _ hf _ (Or.inr (Or.inl rfl))))
    (hag _ (allInM_spec f _ hf _ (Or.inr (Or.inr rfl))))
  obtain ⟨l1,l2,l3⟩ := subSeeds_lbl j m hj
  have hnds : Nondeg P (subSeeds j m) := by
    have hr := (region_at j hj).2 m hm
    unfold subOK at hr
    simp only [Bool.and_eq_true] at hr
    exact nondeg_of_triNd P hP _ l1 l2 l3 hr.1.1
  have e2 : gradient P (reliefResponse j) (subSeeds j m)=g := gradient_affine P _ _ hnds α g
    (hag _ (seeds_in_sub j m hj hm _ (Or.inl rfl))) (hag _ (seeds_in_sub j m hj hm _ (Or.inr (Or.inl rfl))))
    (hag _ (seeds_in_sub j m hj hm _ (Or.inr (Or.inr rfl))))
  rw [e1,←e2]
  unfold gseed
  apply gradient_congr
  · rw [hP _ l1,fpQ_eq _ (by omega)]
  · rw [hP _ l2,fpQ_eq _ (by omega)]
  · rw [hP _ l3,fpQ_eq _ (by omega)]
  · exact resp_eq_hat j hj hv _ (subSeeds_mem j m _ (Or.inl rfl))
  · exact resp_eq_hat j hj hv _ (subSeeds_mem j m _ (Or.inr (Or.inl rfl)))
  · exact resp_eq_hat j hj hv _ (subSeeds_mem j m _ (Or.inr (Or.inr rfl)))

/-- The gradient of `r_j` on a classified star face is the assigned one. -/
theorem face_grad (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (j : Nat) (hj : j<136) (hv : valAt j=true)
    (f : Nat × Nat × Nat) (hnd : Nondeg P f) (hc : classOK j f=true) :
    gradient P (reliefResponse j) f=gAssign j f := by
  unfold gAssign
  split
  · rename_i h
    exact gradient_zero P _ f (reliefResponse_off j hj _ (noneInM_spec f _ h _ (Or.inl rfl)))
      (reliefResponse_off j hj _ (noneInM_spec f _ h _ (Or.inr (Or.inl rfl))))
      (reliefResponse_off j hj _ (noneInM_spec f _ h _ (Or.inr (Or.inr rfl))))
  · split
    · rename_i _ h; exact grad_sub P hP j 0 hj (by decide) hv f hnd h
    · split
      · rename_i _ _ h; exact grad_sub P hP j 1 hj (by decide) hv f hnd h
      · rename_i h0 h1 h2
        unfold classOK at hc
        simp only [Bool.or_eq_true] at hc
        have h2' : allInM f ((subM.getD j []).getD 2 0)=true := by
          rcases hc with ((h|h)|h)|h
          · exact absurd h h0
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        exact grad_sub P hP j 2 hj (by decide) hv f hnd h2'

theorem starCurv_eq_kapA (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : z∈starVerts)
    (j : Nat) (hj : j<136) (hv : valAt j=true) (hc : ∀ f, f∈ustar z → classOK j f=true) :
    starCurv P (ustar z) (reliefResponse j)=kapA j (ustar z) := by
  unfold starCurv curvB kapA
  congr 2
  apply List.map_congr_left
  intro p hp
  obtain ⟨m1,m2⟩ := mem_cycPairs _ p hp
  rw [face_grad P hP j hj hv p.1 (ustar_nondeg P hP z hz _ m1) (hc _ m1),
    face_grad P hP j hj hv p.2 (ustar_nondeg P hP z hz _ m2) (hc _ m2)]

theorem bTab_labels (j : Nat) (hj : j<136) :
    (Fib.CHT.bTab.getD j Fib.CHT.bDflt).z=(bsk j).1 ∧ (Fib.CHT.bTab.getD j Fib.CHT.bDflt).p0=(bsk j).2.1 ∧
    (Fib.CHT.bTab.getD j Fib.CHT.bDflt).p1=(bsk j).2.2.1 ∧ (Fib.CHT.bTab.getD j Fib.CHT.bDflt).p2=(bsk j).2.2.2 := by
  have hl : j<Fib.CHT.bTab.length := by rw [Fib.CHT.bTab_length]; exact hj
  have hj' : j<activeBirths.length := by rw [activeBirths_length]; exact hj
  have e := congrArg (fun l => l[j]?) Fib.CHT.births_eq
  simp only [List.getElem?_map,List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hj',Option.map_some,
    Option.some.injEq] at e
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some,bsk_eq j hj',←e]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- **`κ_z(r_j) = a_{z,j}` on every upper star** (AMB Lemma 6.2(1) and localisation). -/
theorem starCurv_resp_value (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : z∈starVerts)
    (j : Nat) (hj : j<136) : starCurv P (ustar z) (reliefResponse j)=Fib.CHT.aTab z j := by
  have hv := val_at j hj
  by_cases h4 : z=(bsk j).1 ∨ z=(bsk j).2.1 ∨ z=(bsk j).2.2.1 ∨ z=(bsk j).2.2.2
  · have hv' := hv
    unfold valAt at hv'
    simp only [Bool.and_eq_true,List.all_eq_true] at hv'
    have hw := hv'.2 z (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact h4)
    obtain ⟨b,hb1,hb2⟩ := lookup_mem' starTab z hz
    have hu : ustar z=b := by unfold ustar; rw [hb1]; rfl
    rw [hb1] at hw
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
    rw [←hu] at hw
    rw [starCurv_eq_kapA P hP z hz j hj hv hw.1,hw.2]
  · have h0 : z≠(bsk j).1 := fun e => h4 (Or.inl e)
    have h1 : z≠(bsk j).2.1 := fun e => h4 (Or.inr (Or.inl e))
    have h2 : z≠(bsk j).2.2.1 := fun e => h4 (Or.inr (Or.inr (Or.inl e)))
    have h3 : z≠(bsk j).2.2.2 := fun e => h4 (Or.inr (Or.inr (Or.inr e)))
    rw [starCurv_resp_local P hP z hz j hj h0 h1 h2 h3]
    unfold Fib.CHT.aTab
    obtain ⟨e0,e1,e2,e3⟩ := bTab_labels j hj
    rw [Fib.CHT.aOf_miss]
    unfold Fib.CHT.hit
    rw [e0,e1,e2,e3]
    simp [h0,h1,h2,h3]

theorem helpers_ok : (List.range' 10 68++List.range' 80 68).all (fun z => starVerts.contains z)=true := by
  decide +kernel

theorem helper_mem (z : Nat) (hz : Fib.CHT.IsActiveHelper z) : z∈starVerts := by
  have h := List.all_eq_true.mp helpers_ok z (by
    rw [List.mem_append,List.mem_range'_1,List.mem_range'_1]; unfold Fib.CHT.IsActiveHelper at hz; omega)
  simpa using h

/-- **Adapter for FIB5a:** localisation holds on `ustar z` for every active helper of guards 0, 1. -/
theorem localised_ustar (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : Fib.CHT.IsActiveHelper z)
    (j : Nat) (hj : j<136) : Fib.CHT.Localised P (ustar z) z j :=
  starCurv_resp_value P hP z (helper_mem z hz) j hj

/-- **FIB5a's helper inequality on `ustar z`, without the flatness and localisation premises.** -/
theorem curv_helper_pos_ustar (z : Nat) (hz : Fib.CHT.IsActiveHelper z) (P : Nat → Q2)
    (hP : ∀ v, v<285 → P v=fpPt v) (Hh R : Nat → Rat)
    (hc0 : 0≤starCurv P (ustar z) (heightsAt Hh reliefZero))
    (rho eps : Rat) (hrho : 0<rho) (heps : eps≤Fib.CHT.epsM)
    (hR : ∀ j, j<136 → ∃ e, 0≤e ∧ e≤eps ∧ R j=rho*(Fib.CHT.tRel j+e)) :
    0<starCurv P (ustar z) (heightsAt Hh R) := by
  rw [starCurv_ustar P hP Hh R z (helper_mem z hz)]
  have hl : psum 136 (fun j => R j*R j*starCurv P (ustar z) (reliefResponse j))=
      psum 136 (fun j => R j*R j*Fib.CHT.aTab z j) :=
    Fib.CHT.psum_congr _ _ _ (fun j hj => by rw [starCurv_resp_value P hP z (helper_mem z hz) j hj])
  have hle : psum 136 (fun j => rho*rho*(Fib.CHT.aTab z j*Fib.CHT.tRel j*Fib.CHT.tRel j-
      eps*(Fib.CHT.nPart (Fib.CHT.aTab z j)*(2*Fib.CHT.tRel j+1))))≤psum 136 (fun j => R j*R j*Fib.CHT.aTab z j) := by
    apply Fib.CHT.psum_le
    intro j hj
    obtain ⟨e,he0,he,hRj⟩ := hR j hj
    rw [hRj]
    exact Fib.CHT.pt_bound _ _ _ _ _ (Fib.CHT.tRel_nonneg j) he0 he (Rat.le_trans heps Fib.CHT.epsM_le_one)
  rw [Fib.CHT.psum_lin] at hle
  have hs := Fib.CHT.sign_helper z hz
  have hBn := Fib.CHT.sumB_nonneg z
  have hm := Rat.mul_le_mul_of_nonneg_left heps hBn
  have hpos : 0<Fib.CHT.sumA z-eps*Fib.CHT.sumB z := by unfold Fib.CHT.sumA Fib.CHT.sumB at *; grind
  have hrr := Rat.mul_pos (Rat.mul_pos hrho hrho) hpos
  unfold Fib.CHT.sumA Fib.CHT.sumB at hrr
  grind

end ConvexUnfolding.SectionI.Ext
