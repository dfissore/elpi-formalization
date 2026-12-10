From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import tree tree_prop ctx tree_vars unif fresh sig_lattice sig_compat valid_tree min_max_disj disj_tree.
From elpi.apps Require Import derive derive.std.
From HB Require Import structures.

Lemma catfDI (C:choiceType) T (m:{fmap C -> T}) q: 
  m.[\q] + m.[&q] = m.
Proof.
  apply/fmapP => k; rewrite fnd_cat fnd_rem fnd_restrict domf_restrict in_fsetI.
  by case: (k\in q) => //=; case: fndP => //.
Qed.

Lemma vars_sigma_rem_sub s x:
  vars_sigma s.[~ x] `<=` vars_sigma s .
Proof.
  rewrite fsubUset /vars_sigma domf_rem fsubDset (fsetUC (domf s)) fsetUA fsubsetUr/=.
  by rewrite (fsubset_trans (codom_vars_sub _ _) (fsubsetUl _ _)).
Qed.

Lemma vars_sigma_set s k t:
  vars_sigma s.[k<-t] = vars_sigma s.[~k] `|` (k |` vars t).
Proof.
  rewrite/vars_sigma dom_setf codom_vars_set domf_rem.
  rewrite (fsetUC _ (vars t)) (fsetUC _ (k |` _)) 2!fsetUA.
  rewrite (fsetUC _ (_ `\ _)) fsetUA .
  by rewrite fsetUDr (fsetUC (domf s)) fsetDv fsetD0.
Qed.

Lemma snil_exists (s: Sigma):
  s != fmap0 -> exists k, k \in domf s.
Proof.
  case: (set0IN (domf s)) => //.
  by move=> /fmap_nil->; rewrite eqxx.
Qed.

Lemma leqABBA a b:
  a <= b -> b <= a -> a = b.
Proof. by (do 2 case: maxn_idPl); rewrite// maxnC => ->. Qed.

Lemma cat_eqr (C:choiceType) K (a b: {fmap C -> K}):
  a = b + a -> domf b # domf a -> b = fmap0.
Proof.
  move=> ->; rewrite domf_cat fdisjointXU.
  case: (set0IN (domf b)) => [/fmap_nil//|[k kb]]/andP[/fdisjointP/(_ _ kb)].
  by rewrite kb.
Qed.

Lemma sub_cat (K:choiceType) T (a b : {fmap K -> T}): 
  domf a `<=` domf b -> a + b = b.
Proof.
  move=> H; apply/fmapP => x; rewrite fnd_cat.
  case: fndP => //xb; rewrite not_fnd//; apply/contra/xb.
  by apply/fsubsetP.
Qed.

Lemma catxxI (K:choiceType) T (x : {fmap K -> T}) k: x + x.[&k] = x.
Proof. 
  apply/fmapP => key.
  rewrite !fnd_cat !fnd_restrict !domf_restrict in_fsetI.
  case: fndP => //kx; rewrite (andbF,andbT)//=.
  by case: ifP => //->.
Qed.

Definition getIL (C:choiceType) T (a b:{fmap C -> T}) x (H: x \in domf a `&` domf b): x \in domf a.
Proof. by move: H; rewrite in_fset => /andP[]. Defined.

Definition getIR (C:choiceType) T (a b:{fmap C -> T}) x (H: x \in domf a `&` domf b): x \in domf b.
Proof. by move: H; rewrite in_fset => /andP[]. Defined.

Lemma getILP (C:choiceType) T (a b:{fmap C -> T}) x (xa: x \in domf a) (xab: x \in domf a `&` domf b):
  a [` getIL xab] = a [`xa].
Proof. by apply/add_some; rewrite -!in_fnd. Qed.

Lemma getIRP (C:choiceType) T (a b:{fmap C -> T}) x (xa: x \in domf b) (xab: x \in domf a `&` domf b):
  b [` getIR xab] = b [`xa].
Proof. by apply/add_some; rewrite -!in_fnd. Qed.

Lemma restrict_fnd (X: choiceType) T v (e:{fmap X -> T}) x 
  (ve : v \in domf e) (vex: v \in domf e.[&x]): 
  e.[&x] [`vex] = e.[ve].
Proof. by apply/add_some; rewrite -!in_fnd fnd_restrict ifT//; move: vex; rewrite domf_restrict in_fsetI => /andP[]. Qed.

Lemma rem_fnd (X: choiceType) T v (e:{fmap X -> T}) x 
  (ve : v \in domf e) (vex: v \in domf e.[\x]): 
  e.[\x] [`vex] = e.[ve].
Proof. by rewrite restrict_fnd. Qed.

Lemma set_fnd (X: choiceType) T k v (e:{fmap X -> T})
  (vex: k \in domf e.[k <- v]): 
  e.[k <- v] [`vex] = v.
Proof. by apply/add_some; rewrite -!in_fnd fnd_set eqxx. Qed.

Lemma getV_inj x y: getV x = getV y -> x = y.
Proof. by case: x; case: y => //x y/=->. Qed.

Lemma cardf_in (K:choiceType) x (s:{fset K}): (x \in s) ->
  #|` x |` s| = #|` s `\ x|.+1.
Proof. by move=> xs; rewrite (cardfsD1 x) in_fsetU in_fset1 eqxx/= fsetDUl rem1 eqxx fset0U. Qed.

Lemma setf_in (K:choiceType) T (m:{fmap K -> T}) v (vm: v \in domf m):
  m.[v <- m.[vm]] = m.
Proof. by apply/fmapP => k; rewrite fnd_set/=; case: eqP => //->; rewrite in_fnd. Qed.

Lemma catxzx (K:choiceType) (T: Type) (z x: {fmap K -> T}):
  x + (z + x) = z + x.
Proof.
  apply/fmapP => r; rewrite !fnd_cat domf_cat in_fsetU.
  by case: fndP => //zx; rewrite (orbF,orbT)//; case: fndP.
Qed.

Lemma notin_setC (K:choiceType) T (m: {fmap K -> T}) k v:
  k \notin domf m -> m.[k <- v] = (fmap0.[k <- v] + m).
Proof.
  by move=> km; rewrite cat_set_eq disjoint_catfC//dom_setf fsetU0 fdisjointX1.
Qed.

Lemma fsetIsub (K:choiceType) (T: Type) (s : {fmap K -> T}) (j: {fset K}):
  domf s `<=` j -> s.[& j] = s.
Proof.
  move=> H; apply/fmapP => k.
  rewrite fnd_restrict; case: fndP => //ks; last by rewrite if_same.
  by rewrite (fsubsetP H _ ks).
Qed.

Lemma fsetI_domf_restr (K:choiceType) (V:Type) (m: {fmap K -> V}) (k: {fset K}):
  m.[& domf m.[& k]] = m.[&k].
Proof.
  apply/fmapP => key; rewrite !fnd_restrict domf_restrict in_fsetI.
  by case: fndP => //=km; rewrite (andbT,andbF)//if_same.
Qed.

Lemma fsetI_disj_popL (K:choiceType) (V:Type) (e1: {fmap K -> V}) (x y: {fset K}):
  domf e1 # x -> e1.[& x `|` y] = e1.[& y].
Proof.
  move=> D; apply/fmapP => key; rewrite// !fnd_restrict in_fsetU.
  case: fndP => //ke1; last by rewrite !if_same.
  by rewrite (negbTE (fdisjointP D _ ke1))//.
Qed.

Lemma domf_next_subst_sub s A:
  domf (next_subst s A) `<=` domf s `|` vars_tree A.
Proof.
  rewrite/next_subst.
  elim_tree A s => /=; only 1-3: by rewrite fsubsetUl.
    by rewrite (fsubset_trans (HA _))//fsetUS//-!fsetUA fsubsetUl.
    by rewrite (fsubset_trans (HB _))//= fsetUC fsubsetU// fsetUS (orbT,fsubsetUl).
  rewrite !push/=; case: ifP => //= H; last first.
    by rewrite (fsubset_trans (HA _))//fsetUS//-fsetUA fsubsetUl.
  rewrite (fsubset_trans (HB _))//fsubUset (fsubset_trans (HA _))/=.
    by rewrite fsubsetU//fsubsetU(orbT,fsubsetUr).
  by rewrite fsetUS//-fsetUA fsubsetUl.
Qed.

Lemma codom_vars_next_subst_sub s A:
  codom_vars (next_subst s A) `<=` codom_vars s `|` vars_tree A.
Proof.
  rewrite/next_subst.
  elim_tree A s => /=; only 1-3: by rewrite fsubsetUl.
    by rewrite (fsubset_trans (HA _))//fsetUS//-!fsetUA fsubsetUl.
    by rewrite (fsubset_trans (HB _))//= fsetUC fsubsetU// fsetUS (orbT,fsubsetUr).
  rewrite !push/=; case: ifP => //= H; last first.
    by rewrite (fsubset_trans (HA _))//fsetUS//-fsetUA fsubsetUl.
  rewrite (fsubset_trans (HB _))//fsubUset (fsubset_trans (HA _))/=.
    by rewrite fsubsetU//fsubsetU(orbT,fsubsetUr).
  by rewrite fsetUS//-fsetUA fsubsetUl.
Qed.

Lemma andbxX a b: a && b -> b.
Proof. by move=> /andP[]. Qed.

Lemma andbXx a b: a && b -> a.
Proof. by move=> /andP[]. Qed.

Lemma deref_in (s:Sigma) (v:V) (vs : v \in s): idempotent s -> deref s s.[vs] = s.[vs].
Proof. by move=> A; have:= deref2 (Tm_V v) A; rewrite/=in_fnd. Qed.

Definition env := {fmap V -> S}.

Definition is_env (x : env) := unit.
Lemma is_env_inhab : forall x, is_env x. Proof. exact (fun x => tt). Qed.
Definition env_eqb (x y : env) := x == y.
Lemma env_eqb_correct : forall x, eqb_correct_on env_eqb x. Proof. by move=>??/eqP. Qed.
Lemma env_eqb_refl : forall x, eqb_refl_on env_eqb x. Proof. by move=>?; exact: eqxx. Qed.
Elpi derive.eqbOK.register_axiomx env is_env is_env_inhab env_eqb env_eqb_correct env_eqb_refl.
HB.instance Definition _ : hasDecEq env := Equality.copy env _.

Section all_weak.

  Definition all_weak (e: env) :=
    [forall x: domf e, e.[valP x] == weak e.[valP x]].

  Lemma all_weakP (e:env):
    reflect (forall x (xe : x \in domf e), e.[xe] = weak e.[xe]) (all_weak e).
  Proof.
    case A: all_weak; move/forallP:A; constructor.
      by move=> x xe; move: (A [`xe]); rewrite valPE => /eqP<-.
    by apply/contra_not/A => {}A [x xe]; rewrite valPE -A.
  Qed.

  Lemma all_weak0: all_weak fmap0.
  Proof. by apply/all_weakP. Qed.

  Lemma all_weak1 k ty: all_weak [fmap].[k<-weak ty].
  Proof.
    apply/all_weakP => x/[dup]; rewrite {1}dom_setf fsetU0 in_fset1.
    by move=> /eqP->xe; rewrite set_fnd weak2.
  Qed.

  Lemma all_weak_sub e1 e2: all_weak (e1 + e2) -> (all_weak e1.[\domf e2] * all_weak e2).
  Proof.
    move=> /all_weakP H; split; apply/all_weakP => x.
      move=> /[dup]; rewrite {1}domf_rem in_fsetD => /andP[x2 x1] xP.
      have x12: x \in domf (e1 + e2) by rewrite domf_cat in_fsetU x1.
      by have {H}:= H _ x12; rewrite getf_catl// rem_fnd.
    move=> x2.
    have x12: x \in domf (e1 + e2) by rewrite domf_cat in_fsetU x2 orbT.
    by have {H}:= H _ x12; rewrite getf_catr//.
  Qed.

  Lemma all_weak_rem z k: all_weak z -> all_weak z.[\k].
  Proof.
    move=>/all_weakP H; apply/all_weakP => x /[dup].
    rewrite {1}domf_rem in_fsetD => /andP[xk xz] xzk.
    by have:= H _ xz; rewrite rem_fnd.
  Qed.

  Lemma all_weak_cat (a b: env):
    all_weak (a + b) = all_weak a.[\domf b] && all_weak b.
  Proof.
    apply/all_weakP; case: ifP.
      move=> /andP[/all_weakP wab /all_weakP wb] x /[dup] + xab; rewrite {1}in_fsetU in_fsetD.
      case: (boolP (_ \in _)).
        by move=> xb _; rewrite getf_catr.
      move=> xb; rewrite orbF => xa; rewrite getf_catl//=.
      have {}xab: x \in domf a.[\domf b] by rewrite domf_rem in_fsetD xb.
      by have:= wab _ xab; rewrite rem_fnd.
    apply/contraFnot => H; apply/andP; split; apply/all_weakP.
      move=> x /[dup]; rewrite {1}domf_rem in_fsetD => /andP[xb xa] xab.
      rewrite rem_fnd.
      have {}xab: x \in domf (a + b) by rewrite domf_cat in_fsetU xa.
      by have:= H _ xab; rewrite getf_catl.
    move=> x xb; have xab: x \in domf (a + b) by rewrite domf_cat in_fsetU xb orbT.
    by have:= H _ xab; rewrite getf_catr.
  Qed.

  Definition all_weak_set e k v: all_weak e -> all_weak e.[k<-weak v].
  Proof. by move=> H; rewrite cat_set_eq all_weak_cat all_weak_rem//all_weak1. Qed.

End all_weak.

Hint Resolve all_weak0 : core.

(* Lemma cincl_is_det_sig a b: cincl a b ->  is_det_sig b ->  is_det_sig a.
Proof.
  elim: a b => //=[|m f Hf a Ha]//=.
    by move=> [|[]]//=[[|[]]|[]]//=.
  case: m => -[|[]]//f' a'; rewrite cincl_arr/= => /andP[] _ /Ha; auto.
Qed. *)

Fixpoint typechecks (sP : sigT) (sV : env) (tm : Tm) : option (env * S) :=
let map_sV := omap (pair sV) in
match tm with
| Tm_V v => map_sV sV.[?v]
| Tm_P p => map_sV sP.[?p]
| Tm_App h bo =>
  match typechecks sP sV h with
  | None => None
  | Some (sV, (arr m l r)) =>
      match typechecks sP sV bo with
      | None => 
        if bo is Tm_V v then Some (sV.[v <- weak l], r)
        else None
      | Some (sV, tyb) => 
        if compat_type tyb l then Some (sV, r)
        else None
      end
  | _ => None
  end
end.

Lemma fnd_catP (K: choiceType) (V: Type) (x:K) (a b: {fmap K -> V}) (xP : x \in domf (a + b)):
  (a + b)[`xP] = 
    if b.[?x] is Some v then v
    else if a.[?x] is Some v then v
    else (a + b)[`xP].
Proof.
  apply/add_some; rewrite -in_fnd fnd_cat.
  case: fndP => //xb.
  case: fndP => //xa.
  by exfalso; rewrite domf_cat in_fsetU (negbTE xa) (negbTE xb) in xP.
Qed.

Definition tc_covers (v: {fset V}) (ext old new: env) :=
  [&& domf ext `<=` v, all_weak ext, v `<=` domf new & domf ext # domf old].

Lemma tc_covers00 x y: tc_covers fset0 fmap0 x y.
Proof. by apply/and3P; rewrite fdisjoint0X all_weak0 andbT. Qed.

Lemma tc_covers10 v x y: v \in domf y -> tc_covers [fset v] fmap0 x y.
Proof. by move=> H; rewrite /tc_covers/= fsub1set fdisjoint0X all_weak0 H !andbT/=. Qed.

Lemma tc_covers11 s m x y k v:
  tc_covers s m x y ->
  tc_covers (s `|` [fset k]) m x y.[k <- v].
Proof.
  move=> /and4P[ms aw sy mx]; apply/and3P.
  rewrite (fsubset_trans ms (fsubsetUl _ _)) dom_setf fsubUset.
  by rewrite (fsubset_trans sy (fsubsetUr _ _)) fsubsetUl aw.
Qed.

Lemma tc_covers_cl s m x y:
  tc_covers s m x y ->
  tc_covers s m x (x + y).
Proof.
  move=> /and4P[ms aw sy mx]; apply/and3P.
  by rewrite ms aw domf_cat (fsubset_trans sy (fsubsetUr _ _)).
Qed.

Definition tc_coversE (v: {fset V}) (old new: env) :=
  exists2 ext : env, new = ext + old & tc_covers v ext old new.

Lemma tc_coversE0 env: tc_coversE fset0 env env.
Proof. by exists fmap0; rewrite (cat0f, tc_covers00). Qed.

Lemma tc_coversE1 v e: v \in domf e -> tc_coversE [fset v] e e.
Proof. by exists fmap0; rewrite (cat0f, tc_covers10). Qed.

Lemma tc_coversE_cat x s1 s2 y1 y2:
  tc_coversE s1 x y1 ->
  tc_coversE s2 x y2 ->
  tc_coversE (s1 `|` s2) x (y1 + y2).
Proof.
  move=> [k->{y1}/and4P[ks1 wk s1kx kx]][z->{y2}/and4P[zs2 wz s2zx zx]].
  rewrite -catfA catxzx catfA.
  exists (k + z); rewrite///tc_covers !domf_cat all_weak_cat// !fsubUset.
  rewrite fdisjointUX kx zx (fsubset_trans ks1 (fsubsetUl _ _)).
  rewrite (fsubset_trans zs2 (fsubsetUr _ _)) wz all_weak_rem//=.
  rewrite (fsubset_trans s1kx)//.
    by rewrite (fsubset_trans s2zx)// domf_cat -fsetUA fsubsetUr.
  by rewrite domf_cat -fsetUA fsetUS// fsubsetUr.
Qed.

Lemma tc_coversE_catr s x y: tc_coversE s x y -> tc_coversE s x (x + y).
Proof. by move=> [k->]; rewrite catxzx; exists k. Qed.

Lemma tc_covers_set s old new k ty:
  k \notin new ->
  tc_coversE s old new ->
  tc_coversE (s `|` [fset k]) old new.[k <- weak ty].
Proof.
  move=> knew [x? /and4P[xs aw + xo]]; subst; rewrite domf_cat => sxo.
  have kold : k \notin old.
    by move: knew; rewrite !FinmapInE.inE => /norP[].
  exists x.[k <- weak ty].
    by rewrite setf_catl remf1_id.
  apply/and3P; rewrite !dom_setf domf_cat !fsubUset fsubsetUr.
  rewrite (fsubset_trans xs (fsubsetUl _ _))/= (fsubset_trans sxo (fsubsetUr _ _)).
  by rewrite fdisjointUX fdisjoint1X kold fsub1set in_fsetU in_fset1 eqxx all_weak_set.
Qed.

Lemma tc_coversE_trans s1 s2 g1 g2 g3:
  tc_coversE s1 g1 g2 -> tc_coversE s2 g2 g3 -> tc_coversE (s1 `|` s2) g1 g3.
Proof.
  move=> [x->/and4P[xs1 aw1 +xg1]]; rewrite domf_cat => s1x.
  move=> [y->/and4P[ys2 aw2]]; rewrite !domf_cat catfA fsetUA fdisjointXU => s2x /andP[yx yg1].
  exists (y+x) => //; apply/and4P; rewrite !domf_cat fdisjointUX yg1.
  rewrite !fsubUset s2x (fsubset_trans ys2 (fsubsetUr _ _)) all_weak_cat//all_weak_rem//.
  by rewrite (fsubset_trans xs1 (fsubsetUl _ _)) (fsubset_trans s1x)//-fsetUA fsubsetUr .
Qed.

Lemma coversE_typechecks sP g t r:
  typechecks sP g t = Some r -> 
    tc_coversE (vars t) g r.1.
Proof.
  elim: t g r => [p|v|f Hf a Ha] g r/=.
    by case: fndP => //pP[<-]; apply tc_coversE0.
    by case: fndP => //pP[<-]; apply tc_coversE1.
  case TF: typechecks => [[gf [|m tf ta]]|]//.
  have /={}Hf := Hf _ _ TF; subst.
  case TA: typechecks => [[ga tb]|].
    case: ifP => //CT[<-{r}].
    have /={}Ha := Ha _ _ TA.
    by apply: tc_coversE_trans Ha.
  case: a TA {Ha} => //=v.
  case: fndP => //vx _ [<-{r}]//=.
  by apply: tc_covers_set.
Qed.

Lemma coversE_typechecksV prog ef a r t (ty:S) tfx:
  match typechecks prog ef a with
    | Some (sV, tyb) => if compat_type tyb t then Some (sV, ty) else None
    | None =>
    match a with
    | Tm_V v => Some (ef.[v <- weak tfx], ty)
    | _ => None
    end
  end = Some r -> tc_coversE (vars a) ef r.1.
Proof.
  case T: typechecks => [[ea ta]|].
    case: ifP => // _ [<-]/=; apply: coversE_typechecks T.
  case: a T => //= V; case: fndP => //vef _ [<-]/=.
  rewrite notin_setC//; eexists => //.
  by rewrite/tc_covers domf_cat dom_setf fsetU0 all_weak1 fdisjoint1X fsubsetUl fsubset_refl.
Qed.

Lemma typechecks_app sP sV f a: 
  typechecks sP sV (Tm_App f a) =
    match typechecks sP sV f with
  | None => None
  | Some (sV, (arr m l r)) =>
      match typechecks sP sV a with
      | None => 
        if a is Tm_V v then Some (sV.[v <- weak l], r)
        else None
      | Some (sV, tyb) => 
        if compat_type tyb l then Some (sV, r)
        else None
      end
  | _ => None
  end.
Proof. by []. Qed.

Lemma typechecks_P sP sV p: 
  typechecks sP sV (Tm_P p) = omap (pair sV) sP.[?p].
Proof. by []. Qed.

Lemma typechecks_V sP sV v: 
  typechecks sP sV (Tm_V v) = omap (pair sV) sV.[?v].
Proof. by []. Qed.

Definition simpl_typechecks := (typechecks_app, typechecks_P, typechecks_V).

Definition is_prop t : option env := match t with Some (sV, b (d _)) => Some sV | _ => None end.

Definition typechecks_atom sP sV a : option env :=
match a with
| call t => is_prop (typechecks sP sV t)
| _ => Some sV
end.

Lemma typechecks_atom_cut sP sV: typechecks_atom sP sV cut = Some sV. by []. Qed.
Lemma typechecks_atom_call sP sV a:
  typechecks_atom sP sV (call a) = is_prop (typechecks sP sV a). by []. Qed.

Definition simpl_typechecks_atom:= (typechecks_atom_cut,typechecks_atom_call).

Fixpoint typechecks_atoms sP g atoms :=
match atoms with
| [::] => Some g
| x :: xs => obind (fun g => typechecks_atoms sP g xs) (typechecks_atom sP g x)
end.

Lemma typecheck_atoms_cons sP g x xs:
  typechecks_atoms sP g (x :: xs) = obind (fun g => typechecks_atoms sP g xs) (typechecks_atom sP g x).
Proof. by []. Qed.

Lemma typecheck_atoms_nil s g: typechecks_atoms s g [::] = (Some g). by []. Qed.

Definition simpl_typechecks_atoms:= (typecheck_atoms_cons, typecheck_atoms_nil).

Definition typechecks_rule sP r := 
  typechecks_atoms sP fmap0 (call r.(head) :: r.(premises)).

Lemma simpl_typechecks_rule s r : typechecks_rule s r = 
  typechecks_atoms s fmap0 (call r.(head) :: r.(premises)). by []. Qed.

Definition typechecks_rules (s : sigT) rs :=
  all (typechecks_rule s) rs.

Lemma all_cons T p (x:T) xs: all p (x::xs) = p x && all p xs. by []. Qed.
Lemma all_nil T p: all p (@nil T) = true. by []. Qed.

Lemma simpl_typechecks_rules s rs : 
  typechecks_rules s rs = all (typechecks_rule s) rs. by []. Qed.

Definition typechecks_prog p := typechecks_rules p.(sig) p.(rules).

Lemma simpl_typechecks_prog p : 
  typechecks_prog p = typechecks_rules p.(sig) p.(rules). by []. Qed.

Definition simpl_tc := 
  (simpl_typechecks_prog,
   simpl_typechecks_rules,
   simpl_typechecks_rule,
   simpl_typechecks_atoms,
   simpl_typechecks_atom,
   simpl_typechecks, all_cons, all_nil).


Module spec.
  Fixpoint typecheck (sP : sigT) (sV : env) (tm : Tm) : option S :=
  match tm with
  | Tm_V v => sV.[?v]
  | Tm_P p => sP.[?p]
  | Tm_App h bo =>
    match typecheck sP sV h with
    | None => None
    | Some (arr m l r) =>
        match typecheck sP sV bo with
        | None => None
        | Some tyb => if compat_type tyb l then Some r else None
        end
    | _ => None
    end
  end.

  Lemma typecheck_cat sP g t r k:
    typecheck sP (k + g) t = Some r ->
      typecheck sP g t = Some r \/ typecheck sP g t = None.
  Proof.
    elim: t r => [p/=|v|/=f Hf a Ha] r.
      by case: fndP => //pP[<-{r}]; left.
      rewrite /typecheck fnd_cat; case: fndP => vg; last by right.
      by move=> [<-]; left.
    case TF: typecheck => [[|m tf ta]|]//.
    case TA: typecheck => [tb|]//.
    case: ifP => // C [<-{r}].
    have{Hf}:= Hf _ TF => -[]->; last by right.
    have{Ha}:= Ha _ TA => -[]->; last by right.
    by rewrite C; left.
  Qed.

  Lemma typecheck_catN sP g t k:
    typecheck sP (k + g) t = None -> typecheck sP g t = None.
  Proof.
    elim: t => [p/=|v|/=f + a +].
      by case: fndP => //pP[<-{r}]; left.
      by rewrite /typecheck fnd_cat; case: fndP => vg//.
    case TF: typecheck => [t|]//; last by move=> ->.
    case: (typecheck_cat TF) => ->// _.
    case: t {TF} => // _ tf ta.
    case TA: typecheck => [t'|]; last by move=> ->.
    case: (typecheck_cat TA) => ->//.
  Qed.

  Lemma typecheck_cat1 sP g t r k:
    typecheck sP g t = Some r ->
    typecheck sP (k + g) t = Some r.
  Proof.
    elim: t r => [p/=|v|/=f Hf a Ha] r.
      by case: fndP => //.
      by rewrite /typecheck fnd_cat; case: fndP.
    case TF: typecheck => [[|m tf ta]|]//.
    case TA: typecheck => [tb|]//.
    case: ifP => // C [<-{r}].
    by rewrite (Hf _ TF) (Ha _ TA) C.
  Qed.
  
  Lemma typechecks_correct sP g tm:
    match typechecks sP g tm with
    | None => typecheck sP g tm = None
    | Some (g,s) => typecheck sP g tm = Some s
    end.
  Proof.
    elim: tm g => [p|v|f Hf a Ha] g//=.
      by case: fndP => //.
      by case: fndP => //=vg; rewrite in_fnd.
    have{Hf}:= Hf g; case TF: typechecks => [[gf tf]|]//=; last by move=>->.
    have [xf/= ? _] := coversE_typechecks TF; subst.
    case: tf TF => [err|m tf ta] TF TF'.
      by have:= typecheck_cat TF' => -[]->//.
    move: {Ha} (Ha (xf + g)).
    case TA: typechecks => [[ga tb]|] TA'.
      have [xa/= ?] := coversE_typechecks TA; subst.
      case: ifP => CT.
        by rewrite (typecheck_cat1 _ TF') TA' CT.
      case: (typecheck_cat TF') => ->//.
      rewrite catfA in TA'.
      by case: (typecheck_cat TA') => ->//; rewrite CT.
    case V: (is_var a).
      case: a V TA TA' => //v _.
      rewrite/typechecks{1}/typecheck fnd_cat.
      case: fndP => // vgf.
      case: fndP => //vxf _ _.
      have H: v  \notin domf (xf + g) by rewrite domf_cat in_fsetU (negbTE vxf).
      rewrite notin_setC// (typecheck_cat1 _ TF') /typecheck !fnd_cat (negbTE H).
      by rewrite fnd_set eqxx compat_type_WS compat_type_refl.
    set X := (match a with Tm_V _ => _ | _ => _ end).
    replace X with (@None (env * S)); last by destruct a.
    case: (typecheck_cat TF') => ->//{X}.
    by rewrite (typecheck_catN TA').
Qed.
End spec.

Module Test.
  Local Notation p := (b (d Pred)).
  Local Notation f := (b (d Func)).
  Local Notation e := (b Exp).
  Local Notation V1 := (IV 0).
  Local Notation V2 := (IV 1).
  Local Notation F := (IV 2).

  Local Definition mkP sym sig r := {| sig := [fmap].[sym <- sig]; rules := [::r] |}.

  Module Once.
    Notation onceSym := (IP 1).
    Definition onceI   := mkR (Tm_App (Tm_P onceSym) (Tm_V V1)) [::call (Tm_V V1); cut].
    Definition onceSig := arr input p f.

    Goal typechecks_prog (mkP onceSym onceSig onceI).
    Proof.
      rewrite !simpl_tc !fnd_set eqxx/=not_fnd//[omap _ _]/=.
      by rewrite[is_prop _]/= andbT/Option.bind/oapp !fnd_set eqxx.
    Qed.
  End Once.
  
  Module Do.
    Notation doSym := (IP 2).
    Definition doI   := mkR (Tm_App (Tm_P doSym) (Tm_V V1)) [::call (Tm_V V1)].
    Definition doSig := arr input f f.

    Goal typechecks_prog (mkP doSym doSig doI).
    Proof.
      rewrite !simpl_tc !fnd_set eqxx[omap _ _]/=/doSig simpl_tc not_fnd//[is_prop _]/=.
      rewrite /Option.bind/oapp !simpl_tc !fnd_set [is_prop _]/=.
      by rewrite /Option.bind/oapp !simpl_tc.
    Qed.
  End Do.
  
  (* apply F X :- F X. *)
  Module Apply.
    Notation applySym := (IP 3).
    Definition applyI   := mkR (Tm_App (Tm_App (Tm_P applySym) (Tm_V F)) (Tm_V V1)) [::call (Tm_App (Tm_V F) (Tm_V V1))].
    Definition applySig := arr input (arr input e f) (arr input e f).

    Goal typechecks_prog (mkP applySym applySig applyI).
    Proof.
      rewrite !simpl_tc !fnd_set eqxx [omap _ _]/=/applySig.
      cbn match. rewrite simpl_tc not_fnd// [omap _ _]/=.
      cbn match; rewrite/Option.bind/oapp/is_prop.
      rewrite !simpl_typechecks !FmapE.fmapE not_fnd//.
      rewrite [omap _ _]/=; cbn match.
      rewrite !simpl_tc !fnd_set [omap _ _]/=.
      cbn match; rewrite !simpl_tc !fnd_set [is_prop _]/=.
      by rewrite /Option.bind/oapp !simpl_tc.
    Qed.
  End Apply.

  Module map.
    Local Definition map := IP 0.
    Local Definition cons := IP 10.
    Local Definition nil := IP 11.
    Local Definition one := IP 12.
    Local Definition two := IP 13.
    Local Definition four := IP 15.
    Local Notation app := Tm_App.

    Coercion Tm_P : P >-> Tm. 
    Coercion Tm_V : V >-> Tm. 

    Local Definition prop := b (d Pred).
    Local Definition func := b (d Func).
    Definition exp := b Exp.

    Definition mapS := arr input (arr input exp (arr output exp func)) (arr input exp (arr output exp func)).
    Definition consS := arr input exp (arr input exp exp).
    Definition nilS := exp.

    Local Definition X := IV 1.
    Local Definition X' := IV 10.
    Local Definition Y := IV 2.
    Local Definition Y' := IV 20.
    Local Definition F := IV 3.

    Local Definition p' := {|
      sig := [fmap].[map <- mapS].[cons <- consS].[nil <- nilS];
      rules := 
        mkR (app (app (app map F) nil) nil) [::] ::
        mkR (app (app (app map F) (app (app cons X) Y)) (app (app cons X') Y') ) 
          [:: call (app (app F X) X'); call (app (app (app map F) Y) Y')] :: [::]
    |}.

    Local Lemma gthm : get_tm_hd map = inl map.
    Proof. by []. Qed.

    Ltac simpl_tc := rewrite simpl_typechecks ?FmapE.fmapE ?[omap _ _]/=; cbn match; rewrite ?compat_type_refl.
    Ltac simpl_obind:= rewrite /Option.bind/oapp/is_prop.
    Ltac simpl_check_atoms := rewrite typecheck_atoms_cons /typechecks_atom; repeat simpl_tc.

    Local Goal typechecks_prog p'.
    Proof.
      rewrite/typechecks_prog/= andbT/typechecks_rule ![head _]/= ![premises _]/=.
      apply/andP; split.
        simpl_check_atoms; simpl_obind; repeat simpl_tc.
        rewrite/mapS not_fnd//[omap _ _]/=; cbn match; simpl_tc.
        by rewrite simpl_typechecks !FmapE.fmapE/=.
      simpl_check_atoms; simpl_obind; repeat simpl_tc.
      rewrite/mapS not_fnd// [omap _ _]/=; cbn match.
      repeat simpl_tc.
      rewrite/consS not_fnd// [omap _ _]/=/mapS.
      simpl_tc; rewrite not_fnd// [omap _ _]/=; cbn match.
      rewrite compat_type_refl; repeat simpl_tc.
      rewrite/consS not_fnd// [omap _ _]/=/mapS.
      repeat simpl_tc; rewrite/consS not_fnd// [omap _ _]/=/mapS.
      rewrite compat_type_refl; repeat simpl_tc.
      rewrite/func; simpl_check_atoms.
      simpl_obind; simpl_check_atoms; simpl_obind.
      rewrite [compat_type _ _]/=; cbn match.
      by repeat simpl_tc.
    Qed.
  End map. 
End Test.

Definition deref_atom s a :=
  match a with
  | cut => cut
  | call t => call (deref s t)
  end.

Definition deref_atoms s l := map (deref_atom s) l.

Lemma vars_atom_deref s t:
  vars_atom (deref_atom s t) `<=` codom_vars s `|` vars_atom t.
Proof. case: t => //t; rewrite (fsubset_trans (vars_tm_deref_sub _ _))//=. Qed.

Lemma vars_atoms_deref s tail:
  vars_atoms (deref_atoms s tail) `<=`
  codom_vars s `|` vars_atoms tail.
Proof.
  elim: tail => //=x xs IH.
  rewrite !vars_atoms_cons fsubUset fsetUA (fsubset_trans IH); last first.
    by rewrite fsetSU//fsubsetUl.
  by rewrite andbT (fsubset_trans (vars_atom_deref _ _))//fsubsetUl.
Qed.

Section mergeable_env.
  Definition mergeable_env (e1 e2 : env) := 
    [forall x : domf e1 `&` domf e2, compat_type (e1 [` getIL (valP x)]) (e2 [` getIR (valP x)])].

  Lemma mergeable_envP e1 e2:
    reflect (forall x (x1: x \in domf e1) (x2: x \in domf e2), compat_type e1.[x1] e2.[x2]) 
    (mergeable_env e1 e2).
  Proof.
    case M: mergeable_env; constructor.
      move=> x x1 x2.
      have x12: x \in domf e1 `&` domf e2 by rewrite in_fsetI x1.
      by have:= forallP M [`x12]; rewrite getILP getIRP.
    apply/contraFnot/M => {}M; apply/forallP => [[x/[dup]]].
    by rewrite {1}in_fsetI => /andP[x1 x2] x12; rewrite getILP getIRP M.
  Qed.

  Lemma mergeable_envC: commutative mergeable_env.
  Proof.
    by move=> e1 e2; apply/mergeable_envP;
    case: ifP => /mergeable_envP; last apply: contra_not; move=> H x x1 x2;
    rewrite compat_type_comm; apply: H.
  Qed.

  Lemma mergeable_disj (e f:env):
    domf e # domf f -> mergeable_env e f.
  Proof.
    move=> H; apply/mergeable_envP => x x1 x2.
    by have:= fdisjointP H _ x1; rewrite x2.
  Qed.

  Lemma mergeable_env_catL e1 e2 e3:
    mergeable_env (e1 + e2) e3 =
    mergeable_env e1.[\domf e2] e3 && mergeable_env e2 e3.
  Proof.
    apply/mergeable_envP; case: ifP; last apply: contraFnot.
      move=> /andP[/mergeable_envP M1 /mergeable_envP M2] x /[dup] + x12 x3.
      rewrite {1}domf_cat in_fsetU orbC; case: fndP => x1 x2.
        rewrite getf_catr//.
      rewrite getf_catl//.
      have xd: x \in domf e1.[\domf e2] by rewrite domf_rem in_fsetD x1.
      by replace e1.[x2] with e1.[\domf e2].[xd]; rewrite// rem_fnd.
    move=> H; apply/andP; split; apply/mergeable_envP => x.
      move=> /[dup]; rewrite {1}domf_rem in_fsetD => /andP[x2 x1] x12 x3.
      have x12c: x \in domf (e1 + e2) by rewrite domf_cat in_fsetU x1.
      by have:= H _ x12c x3; rewrite getf_catl//rem_fnd.
    move=> x2 x3.
    have x12c: x \in domf (e1 + e2) by rewrite domf_cat in_fsetU x2 orbT.
    by have:= H _ x12c x3; rewrite getf_catr.
  Qed.

  Lemma mergeable_env_catR e1 e2 e3:
    mergeable_env e1 (e2 + e3) = mergeable_env e1 e2.[\domf e3] && mergeable_env e1 e3.
  Proof. by rewrite !(mergeable_envC e1) mergeable_env_catL. Qed.

  Lemma mergeable_env_catLR e1 e2 e3 e4:
    mergeable_env (e1 + e2) (e3 + e4) =
      [&& mergeable_env e1.[\domf e2] e3.[\domf e4], mergeable_env e2 e3.[\domf e4],
          mergeable_env e1.[\domf e2] e4 & mergeable_env e2 e4].
  Proof. by rewrite !mergeable_env_catR !mergeable_env_catL// -andbA//. Qed.

  Lemma mergeable_env_refl: reflexive mergeable_env.
  Proof.
    move=> x; apply/forallP => -[y/[dup]]; rewrite{1}in_fsetI => /andP[yx _] yxx.
    by rewrite getILP getIRP.
  Qed.

  Hint Resolve mergeable_env_refl : core.

  Lemma mergeable_env_setL v ty e:
    mergeable_env fmap0.[v <- ty] e =
      if e.[?v] is Some ty' then compat_type ty ty'
      else true.
  Proof.
    case M: mergeable_env; apply/esym; move/mergeable_envP: M.
      have vv: v \in domf fmap0.[v <- ty] by rewrite dom_setf fsetU0 in_fset1.
      by move=> H; case: fndP => //ve; have:= H _ vv ve; rewrite set_fnd.
    apply/contra_notF.
    move=> + x/[dup]; rewrite {1}dom_setf fsetU0 in_fset1 => +/eqP->{x} vv ve.
    by rewrite set_fnd in_fnd.
  Qed.

  Lemma mergeable_env_IR e1 e2 s: mergeable_env e1 e2 -> mergeable_env e1 e2.[& s].
  Proof.
    move=> /mergeable_envP => H; apply/mergeable_envP => x x1 /[dup].
    rewrite {1}domf_restrict in_fsetI => /andP[xs x2] x2s.
    by rewrite restrict_fnd; apply: H.
  Qed.

  Lemma mergeable_env_remR e1 e2 s: mergeable_env e1 e2 -> mergeable_env e1 e2.[\ s].
  Proof. by apply: mergeable_env_IR. Qed.

  Lemma mergeable_env_IL e1 e2 s: mergeable_env e1 e2 -> mergeable_env e1.[& s] e2.
  Proof. by rewrite !(mergeable_envC _ e2); apply: mergeable_env_IR. Qed.  

  Lemma mergeable_env_remL e1 e2 s: mergeable_env e1 e2 -> mergeable_env e1.[\s] e2.
  Proof. by rewrite !(mergeable_envC _ e2); apply: mergeable_env_remR. Qed.

  Lemma mergeable_env_remRA e1 e2 s: 
    domf e1 `<=` s -> mergeable_env e1 e2.[\ s].
  Proof.
    by move=> H; apply/mergeable_envP => x x1/[dup];
    rewrite {1}domf_rem in_fsetD (fsubsetP H _ x1).
  Qed.

  Lemma mergeable_env_remLA e1 e2 s: 
    domf e2 `<=` s -> mergeable_env e1.[\s] e2.
  Proof. by move=> H; rewrite mergeable_envC mergeable_env_remRA. Qed.

  Lemma mergeable_env_catLRid e1 e2 e:
    mergeable_env (e1 + e) (e2 + e) =
      mergeable_env e1.[\domf e] e2.[\domf e].
  Proof.
    rewrite mergeable_env_catLR mergeable_env_refl (mergeable_env_remLA _ (fsubset_refl _)).
    by rewrite (mergeable_env_remRA _ (fsubset_refl _)) !andbT.
  Qed.

  Lemma mergeable_env0x x: mergeable_env fmap0 x.
  Proof. by apply/forallP => -[z]/[dup]; rewrite {1}in_fsetI//. Qed.

  Lemma mergeable_envx0 x: mergeable_env x fmap0.
  Proof. by rewrite mergeable_envC mergeable_env0x. Qed.
End mergeable_env.

Hint Resolve mergeable_env_refl : core.
Hint Resolve mergeable_env0x mergeable_envx0 : core.

Section mer_cat.
  Definition mer_cat (t1 t2 : env) : env :=
    t1 + [fmap x : domf t2 =>
      if t1.[?val x] is Some ty then min t2.[valP x] ty
      else t2.[valP x]
    ].

  Lemma mer_catE t1 t2 k: 
    (mer_cat t1 t2).[? k] =
    if t1.[?k] is Some a then
      Some (if t2.[?k] is Some c then (min c a) else a)
    else t2.[?k].
  Proof.
    rewrite/mer_cat fnd_cat.
    case: fndP => kt2; case: fndP => kt1; only 3,4: by rewrite not_fnd.
      by rewrite !in_fnd ffunE valPE in_fnd.
    by rewrite in_fnd ffunE not_fnd//valPE.
  Qed.

  Lemma mer_cat_setL v t e:
    mer_cat fmap0.[v <- t] e =
      e.[v <- if e.[?v] is Some t' then min t' t else t].
  Proof.
    apply/fmapP => k; rewrite !mer_catE fnd_set not_fnd// fnd_set.
    by case: ifP => [/eqP ->|kv].
  Qed.

  Lemma mer_catC t1 t2:
    mer_cat t1 t2 = mer_cat t2 t1.
  Proof.
    apply/fmapP => k; rewrite !mer_catE.
    by case: fndP => k1; case: fndP => k2//; rewrite minP.(C)//.
  Qed.

  Lemma mer_catX0 x : mer_cat x fmap0 = x.
  Proof. by apply/fmapP => k; rewrite mer_catE; case: fndP => //kx; rewrite not_fnd//. Qed.

  Lemma mer_cat0X x : mer_cat fmap0 x = x.
  Proof. by rewrite mer_catC mer_catX0. Qed.

  Lemma mer_catA: associative mer_cat.
  Proof.
    move=> y x z; apply/fmapP => k.
    rewrite !mer_catE; (do 3 case: fndP) => //kz kx ky.
    by rewrite minP.(A).
  Qed.

  Lemma mer_cat_disj (a b:env): domf a # domf b -> mer_cat a b = a + b.
  Proof.
    move=> ab; apply/fmapP => x; rewrite fnd_cat mer_catE.
    by case: fndP => //xa; case: fndP => ///[dup]; rewrite {1}(negbTE (fdisjointP ab _ xa)).
  Qed.

  Lemma mer_cat2 x: mer_cat x x = x.
  Proof.
    by apply/fmapP => k; rewrite mer_catE; case: fndP => K; rewrite//=minP.(R).
  Qed.

  Lemma mer_cat_catR x y z:
    mergeable_env x y.[\domf z] -> all_weak y ->
    mer_cat x (y+z) = y + mer_cat x z.
  Proof.
    move=> /mergeable_envP mxz wy.
    apply/fmapP => k; rewrite mer_catE fnd_cat !fnd_cat !domf_cat in_fsetU.
    case: fndP => kx; rewrite (orTb,orFb); last first.
      case: fndP => //kz; rewrite in_fnd ffunE valPE not_fnd//.
    have {}mxz := mxz _ kx.
    case: fndP => kz.
      by rewrite in_fnd//ffunE valPE in_fnd//.
    case: fndP => // ky.
    have kyz: k \in domf y.[\domf z] by rewrite domf_rem in_fsetD kz.
    move: (mxz kyz); rewrite rem_fnd => H.
    have:= eqP (forallP wy [`ky]); rewrite valPE => ->.
    by rewrite compat_type_min_max_WS//compat_type_comm.
  Qed.

  Lemma mer_cat_catL x y z:
    mergeable_env x y.[\domf z] -> all_weak y ->
    mer_cat (y+z) x = y + mer_cat z x.
  Proof. by move=> M W; rewrite !(mer_catC _ x) mer_cat_catR//. Qed.

  Lemma mer_cat_catLid x y:
    mer_cat (x+y) y = x+y.
  Proof.
    apply/fmapP => k; rewrite mer_catE fnd_cat.
    by case: fndP => //ky; [rewrite minP.(R)|case: fndP].
  Qed.

  Lemma mer_cat_cat2 x y z:
    mer_cat (x+y) (z+y) = mer_cat x z + y.
  Proof.
    apply/fmapP => k; rewrite fnd_cat !mer_catE !fnd_cat.
    by case: fndP => //ky; rewrite minP.(R).
  Qed.

  Lemma mer_catWC w k:
    mergeable_env w k -> all_weak w -> mer_cat w k = w + k.
  Proof.
    move=> /mergeable_envP M A; apply/fmapP => z.
    rewrite mer_catE fnd_cat;case: fndP => zw; case: fndP => //zk.
    have:= forallP A [`zw]; rewrite valPE => /eqP->.
    rewrite minP.(C) compat_type_min_max_WS//.
  Qed.

  Lemma mer_cat_allW a b: mergeable_env a b ->
    all_weak (mer_cat a b) = all_weak a && all_weak b.
  Proof.
    move=> /mergeable_envP M.
    apply/all_weakP; case: ifP.
      move=> /andP[/all_weakP wa /all_weakP wb]x /[dup]+xab.
      rewrite in_fsetU in_fsetD => /orP[/andP[xb xa]| xb].
        by rewrite getf_catl//.
      rewrite getf_catr//ffunE valPE/=.
      case: fndP => //xa.
      by rewrite wa wb !compat_type_min_max_WS// (weak2, compat_type_WS).
    apply: contraFnot => H; apply/andP; split; apply/all_weakP => x.
      move=> xa.
      have xab: x \in domf (mer_cat a b)by rewrite domf_cat in_fsetU xa.
      have {H} := H _ xab.
      case: (boolP (x \in domf b)) => xb; [rewrite getf_catr//|rewrite getf_catl//].
      rewrite ffunE valPE in_fnd minP.(C) compat_type_wm//.
      by move=> /compat_type_wm1->//.
    move=> xb.
    have xab: x \in domf (mer_cat a b)by rewrite domf_cat in_fsetU xb orbC.
    have {H} := H _ xab; rewrite getf_catr ffunE valPE/=.
    case: fndP => //xa.
    by rewrite minP.(C) compat_type_wm//; move=> /compat_type_wm1->//.
  Qed.

  Lemma mergeable_mer_cat e1 e2 e3:
    mergeable_env e1 (mer_cat e2 e3) = 
      mergeable_env e1 e2 && mergeable_env e1 e3.
  Proof.
    apply/mergeable_envP; case: ifP.
      move=> /andP[/mergeable_envP m12 /mergeable_envP m13] x x1 /[dup] + x12.
      rewrite in_fsetU in_fsetD => /orP[/andP[x3 x2]|x3].
        by rewrite getf_catl//.
      rewrite getf_catr// ffunE valPE/=; case: fndP => //x2.
      apply/(compat_type_trans (m12 _ _ _)).
      rewrite minP.(C) compat_type_min_max//.
      by apply/compat_type_trans/m13; rewrite// compat_type_comm.
    apply: contraFnot => H; apply/andP; split; apply/mergeable_envP => x.
      move=> x1 x2.
      have x23: x \in domf (mer_cat e2 e3) by rewrite domf_cat in_fsetU x2.
      move: (H _ x1 x23); case: (boolP (x \in domf e3)) {H} => x3.
        rewrite getf_catr ffunE valPE in_fnd.
  Abort.

  Lemma mergeable_mer_cat e1 e2 e3:
    mergeable_env e2 e3 ->
    mergeable_env e1 (mer_cat e2 e3) = mergeable_env e1 e2 && mergeable_env e1 e3.
  Proof.
    move=> /mergeable_envP e23.
    apply/mergeable_envP.
    case: ifP.
      move => /andP[/mergeable_envP e12 /mergeable_envP e13] x x1 /[dup] + x23.
      rewrite in_fsetU in_fsetD => /orP[/andP[x3 x2]|x3]; [by rewrite getf_catl|rewrite getf_catr//].
      rewrite ffunE valPE.
      case: fndP => //=x2.
      by apply/(compat_type_trans (e13 _ _ _)); rewrite compat_type_min_max//compat_type_comm//.
    apply: contraFnot => H; apply/andP; split; apply/mergeable_envP.
      move=> x x1 x2.
      have x23: x \in domf (mer_cat e2 e3) by rewrite domf_cat in_fsetU x2.
      have {H} := H _ x1 x23.
      case: (boolP (x \in domf e3)) => x3; last by rewrite getf_catl.
      rewrite getf_catr// ffunE valPE in_fnd => H.
      by apply/(compat_type_trans H); rewrite minP.(C) compat_type_min_max//.
    move=> x x1 x3.
    have x23: x \in domf (mer_cat e2 e3) by rewrite domf_cat in_fsetU x3 orbT.
    have {H} := H _ x1 x23.
    rewrite getf_catr// ffunE valPE; case: fndP => x2// H.
    by apply/(compat_type_trans H); rewrite compat_type_min_max// compat_type_comm.
  Qed.

  (* Lemma mergeable_mer_cat1 e1 e2:
    mergeable_env e1 (mer_cat e1 e2) = mergeable_env e1 e2.
  Proof.
    apply/mergeable_envP; case: ifP => /mergeable_envP H.
      move=> x x1 x12.
      case: (boolP (x \in domf e2)) => xe2.
        by rewrite getf_catr ffunE valPE/= in_fnd minP.(C) compat_type_min_max//.
      by rewrite getf_catl.
    apply: contra_not H => H x x1 x2.
    have x12: x \in domf (mer_cat e1 e2) by rewrite domf_cat in_fsetU x1.
    have {}H := H _ x1 x12; rewrite getf_catr ffunE in_fnd valPE minP.(C).

    Search compat_type min.

    Search compat_type weak.
    apply/mergeable_envP => x x1 /[dup] + x23.
    rewrite {1}domf_cat in_fsetU orbC.
    case: fndP => x3 x2; simpl in x3; last by rewrite getf_catl.
    rewrite getf_catr ffunE valPE/=; case: fndP => //xe2.
    apply/compat_type_trans/compat_type_minR => //.
    by apply/compat_type_trans/e12; rewrite// compat_type_comm.
  Qed. *)

End mer_cat.

Lemma typechecksPx prog t e0 e1 ty k:
  mergeable_env k e1 ->
  typechecks prog e0 t = Some (e1,ty) -> 
    exists2 ty',
      typechecks prog (mer_cat k e0) t = Some (mer_cat k e1,ty') &
      compat_type ty ty'.
Proof.
  elim: t e0 e1 ty => [p/=|v|f Hf a Ha/=] e0 e1 ty M1.
    by case: fndP => //pp [<-<-]//; eexists.
    rewrite !typechecks_V mer_catE; case: fndP => //v0 [??]//; subst.
    case: fndP => //=vk; eexists; rewrite //=compat_type_min_max//.
    by move/mergeable_envP:M1 => /(_ _ vk v0); rewrite compat_type_comm.
  case Tf: typechecks => [[ef [|m tl tr]]|]//.
  case Ta: typechecks => [[ea ta]|]//.
    case: ifP => //C[??]; subst.
    have M1': mergeable_env k ef.
      move: (coversE_typechecks Ta) M1 => /=[?-> _].
      by rewrite mergeable_env_catR => /andP[].
    have {Hf}[tyf->] := Hf _ _ _ M1' Tf.
    rewrite compat_type_comm => /compat_type_arrP[tl' [tr'[? Cl Cr]]]; subst.
    have {Ha}[tya->Ca] := Ha _ _ _ M1 Ta.
    rewrite compat_type_comm. rewrite compat_type_comm in C.
    rewrite (compat_type_trans Cl (compat_type_trans C Ca)).
    by eexists; rewrite//compat_type_comm.
  case: a Ta {Ha} => //=v; case: fndP => //vef _ [??]; subst.
  have M1': mergeable_env k ef.
    by move: M1; rewrite notin_setC//mergeable_env_catR => /andP[].
  have {Hf}[tyf->] := Hf _ _ _ M1' Tf.
  rewrite compat_type_comm => /compat_type_arrP[tl' [tr'[? Cl Cr]]]; subst.
  rewrite mer_catE/=(not_fnd vef); case: fndP => //=vk.
    have C: compat_type k.[vk] tl'.
      rewrite compat_type_comm in Cl.
      have vev: v  \in domf ef.[v <- weak tl] by rewrite dom_setf in_fsetU in_fset1 eqxx.
      move/mergeable_envP: M1 Cl => /(_ _ vk vev); rewrite set_fnd compat_type_WS.
      apply/compat_type_trans.
    have->: mer_cat k ef.[v <- weak tl] = mer_cat k ef.
      apply/fmapP => x; rewrite !mer_catE fnd_set.
      case:eqP => ?; subst => //; rewrite (not_fnd vef) in_fnd compat_type_min_max_WS//.
      by rewrite compat_type_comm (compat_type_trans C)//.
    by rewrite C; eexists; rewrite//compat_type_comm.
  suffices->: (mer_cat k ef).[v <- weak tl'] = mer_cat k ef.[v <- weak tl].
    by eexists; rewrite// compat_type_comm.
  apply/fmapP => x.
  rewrite (compat_type_WSE Cl) !(fnd_set,mer_catE).
  by case: eqP => //->{x}; rewrite not_fnd.
Qed.

Lemma typechecksPKx prog t ew ez ew' ez' tyw tyz:
  mergeable_env ew ez ->
  typechecks prog ew t = Some (ew',tyw) -> 
  typechecks prog ez t = Some (ez',tyz) ->
  compat_type tyz tyw /\ mergeable_env ew' ez'.
Proof.
  elim: t ew ez ew' ez' tyw tyz => [p|v|f Hf a Ha] ew ez ew' ez' tyw tyz M/=.
    by case: fndP => //pp[??][??]; subst.
    by do 2 case: fndP => //=?[??]; subst; split; rewrite//compat_type_comm; apply/mergeable_envP.
  case Tf: typechecks => [[ef [|m tl tr]]|]//.
  case Tf': (typechecks _ _ f) => [[ef' [|m' tl' tr']]|]//.
  have{Hf}[+ Mx]:= Hf _ _ _ _ _ _ M Tf Tf'.
  rewrite compat_type_arr => /and3P[/eqP? Cl Cr]; subst.
  case Ta: typechecks => [[ea ta]|]; case Ta': typechecks => [[ea' ta']|];
  repeat case: ifP => //.
  - by move=> C1 C2 [??][??]; subst; have [] := Ha _ _ _ _ _ _ _ Ta Ta' => //.
  - case: a Ta' Ta {Ha} => //=v; (do 2 case: fndP => //=).
    move=> vef vef' _ [??] C[??][??]; subst; rewrite notin_setC// mergeable_env_catR mergeable_env_remR//.
    by rewrite mergeable_envC mergeable_env_setL in_fnd (compat_type_WSE Cl) compat_type_WS compat_type_comm.
  - case: a Ta' Ta {Ha} => //=v; do 2 case: fndP => //=.
    move=> vef vef' [??] _ C [??][??]; subst; rewrite notin_setC// mergeable_env_catL mergeable_env_remL//.
    by rewrite mergeable_env_setL in_fnd -(compat_type_WSE Cl) compat_type_WS compat_type_comm.
  case: a Ta' Ta {Ha} => //=v; (do 2 case: fndP => //=) => vef vef' _ _ [??][??]; subst.
  rewrite (notin_setC _ vef) (notin_setC _ vef') mergeable_env_catLR !(mergeable_env_remL,mergeable_env_remR)//=.
    by rewrite mergeable_env_setL not_fnd.
    by rewrite mergeable_envC mergeable_env_setL not_fnd.
  by rewrite mergeable_env_setL fnd_set eqxx !compat_type_WS compat_type_comm.
Qed.

Lemma typechecksP prog q t e0 e1 ty:
  typechecks prog e0 t = Some (e1,ty) -> 
    typechecks prog (q+e1) t = Some (q+e1,ty).
Proof.
  (* move=> /[dup]/coversE_typechecks[/=x-> _]{e1}.
  move=>/typechecksPx-/(_ (q + (x + e0))).
  rewrite {1}catfA !mer_cat_catLid. *)
  elim: t q e0 e1 ty => [p/=|v|f Hf a Ha/=] q e0 e1 ty.
    by case: fndP => //=kP[<-<-]/=.
    rewrite/typechecks fnd_cat//=; case: fndP => //v0[<-<-].
    by rewrite v0 in_fnd.
  case Tf: typechecks => [[ef [|mode tl tr]]|]//.
  case Ta: typechecks => [[ea ta]|]//.
    case: ifP => //cal[<-<-]/=.
    have /=[w? Hw] := coversE_typechecks Ta; subst.
    by rewrite catfA (Hf _ _ _ _ Tf)-catfA (Ha _ _ _ _ Ta)/=cal.
  case: a Ta {Ha} => //=v; case: fndP=> //fv _ [<-<-]/=.
  rewrite notin_setC// catfA (Hf _ _ _ _ Tf) fnd_cat (negbTE fv).
  rewrite fnd_cat fnd_set eqxx dom_setf in_fsetU in_fset1 eqxx/=.
  by rewrite compat_type_WS compat_type_refl.
Qed.

Lemma typechecksP' prog t e0 e1 ty:
  typechecks prog e0 t = Some (e1,ty) -> 
    typechecks prog e1 t = Some (e1,ty).
Proof. by move=> /typechecksP-/(_ fmap0); rewrite cat0f. Qed.

Section typechecks_add.

  Definition add_var_subst (e:env * S) (k:V)  :=
    let '(e,ty) := e in
    let ty := weak ty in
    if e.[?k] is Some ty' then
      if compat_type ty ty' then Some e
      else None
    else Some e.[k <- ty].

  Definition typechecks_add p e k t :=
    if typechecks p e t is Some xx then
      add_var_subst xx k
    else None.

  Lemma typechecks_addP prog e v t e':
    typechecks_add prog e v t = Some e' ->
    forall k, typechecks_add prog (k + e') v t = Some (k + e').
  Proof.
    move=> +k.
    rewrite/typechecks_add; case T: typechecks => //[[ex tx]].
    rewrite/add_var_subst/=; case: fndP => //vex.
      case: ifP => //C[<-{e'}]; rewrite (typechecksP _ T).
      by rewrite fnd_cat vex in_fnd C.
    move=> [<-{e'}]; rewrite notin_setC//catfA (typechecksP _ T) -catfA -notin_setC//.
    by rewrite fnd_cat fnd_set dom_setf in_fsetU in_fset1 eqxx/= compat_type_refl.
  Qed.

  Lemma typechecks_addP' prog e v t e':
    typechecks_add prog e v t = Some e' ->
    typechecks_add prog e' v t = Some e'.
  Proof. by rewrite -{2 3}(cat0f e') => /typechecks_addP->. Qed.

  Lemma coversE_typechecks_add prog e1 e2 v t:
    typechecks_add prog e1 v t = Some e2 ->
    tc_coversE (vars t `|` [fset v]) e1 e2.
  Proof.
    rewrite/typechecks_add.
    case T: typechecks => //[[x ty]] A.
    have Ct:= coversE_typechecks T.
    move: A; rewrite/add_var_subst; case: fndP => xe2.
      case: ifP => //W[<-{e2}].
      by apply: tc_coversE_trans Ct (tc_coversE1 _).
    by move=> [<-{e2}]; apply: tc_covers_set.
  Qed.

  Lemma typechecks_addPKx prog v t ew ez ew' ez':
    mergeable_env ew ez ->
    typechecks_add prog ew v t = Some ew' -> 
    typechecks_add prog ez v t = Some ez' ->
    mergeable_env ew' ez'.
  Proof.
    move=> M1; rewrite/typechecks_add.
    case T1: typechecks => [[e1 t1]|]//=.
    case T2: typechecks => [[e2 t2]|]//=.
    have [C M] := typechecksPKx M1 T1 T2.
    (do 2 case: fndP) => //v2 v1; repeat case: ifP; rewrite ?compat_type_WS//.
    - by move=> C1 C2[?][?]; subst.
    - move=> C1 [?][?]; subst; rewrite notin_setC//mergeable_env_catR mergeable_env_remR//.
      by rewrite mergeable_envC mergeable_env_setL in_fnd compat_type_WS (compat_type_trans C).
    - move=> C1 [?][?]; subst; rewrite notin_setC//mergeable_env_catL mergeable_env_remL//.
      by rewrite mergeable_env_setL in_fnd compat_type_WS (compat_type_trans _ C1)// compat_type_comm.
    - move=> [?][?]; subst; rewrite (notin_setC _ v1) (notin_setC _ v2).
      rewrite mergeable_env_catLR !(mergeable_env_remL,mergeable_env_remR)//=.
        by rewrite mergeable_env_setL not_fnd.
        by rewrite mergeable_envC mergeable_env_setL not_fnd.
      by rewrite mergeable_env_setL fnd_set eqxx !compat_type_WS compat_type_comm.
  Qed.

  Lemma typechecks_addPx v prog t e0 e1 k:
    mergeable_env k e1 ->
    typechecks_add prog e0 v t = Some e1 -> 
    typechecks_add prog (mer_cat k e0) v t = Some (mer_cat k e1).
  Proof.
    move=> M1.
    rewrite/typechecks_add.
    case T: typechecks => [[ef ty]|]//=.
    case: fndP => //vef.
      case: ifP => //C[?]; subst.
      have [ty'-> C'] := typechecksPx M1 T.
      rewrite/add_var_subst mer_catE (in_fnd vef) -(compat_type_WSE C').
      case: fndP => vk; rewrite ifT//.
      apply/(compat_type_trans C); rewrite compat_type_min_max//.
      by move/mergeable_envP: M1 => /(_ _ vk vef); rewrite compat_type_comm.
    move=> [?]; subst.
    have M1': mergeable_env k ef.
      by move: M1; rewrite notin_setC//!mergeable_env_catR => /andP[].
    have [ty'->C'] := typechecksPx M1' T.
    rewrite/add_var_subst mer_catE (not_fnd vef).
    rewrite -(compat_type_WSE C').
    case: fndP => //vk.
      have C: compat_type (weak ty) k.[vk].
        have vev: v  \in domf ef.[v <- weak ty] by rewrite dom_setf in_fsetU in_fset1 eqxx.
        by move/mergeable_envP: M1 => /(_ _ vk vev); rewrite set_fnd compat_type_comm.
      have->: mer_cat k ef.[v <- weak ty] = mer_cat k ef.
        apply/fmapP => x; rewrite !mer_catE fnd_set.
        case:eqP => ?; subst => //; rewrite (not_fnd vef) in_fnd compat_type_min_max_WS//.
        by rewrite compat_type_WS in C.
      by rewrite C.
    f_equal.
    apply/fmapP => x.
    rewrite (compat_type_WSE C') !(fnd_set,mer_catE).
    by case: eqP => //->{x}; rewrite not_fnd.
  Qed.

  Lemma typechecks_add_mer_cat p e z w s (zs: z \in domf s) (ws: w \in domf s) r1 r2:
    mergeable_env r1 r2 ->
      typechecks_add p e z s.[zs] = Some r1 ->
      typechecks_add p e w s.[ws] = Some r2 ->
    typechecks_add p r2 z s.[zs] = Some (mer_cat r1 r2) /\
    typechecks_add p r1 w s.[ws] = Some (mer_cat r1 r2).
  Proof.
    move=> M T1 T2.
    have [x Hx /and4P[_ Hx2 _ Hx4]] := coversE_typechecks_add T1.
    have [y Hy /and4P[_ Hy2 _ Hy4]] := coversE_typechecks_add T2.
    subst; move: (M); rewrite mergeable_env_catLRid !remf_id//.
    move=> M'.
    have [mye mxe]: [/\ mergeable_env y e & mergeable_env x e].
      by rewrite !mergeable_disj.
    have [mxy myx]: [/\ mergeable_env x (y + e) & mergeable_env y (x + e)].
      by rewrite !mergeable_env_catR mxe mye !mergeable_env_remR//= mergeable_envC.
    have:= typechecks_addPx mxy T2.
    have:= typechecks_addPx myx T1.
    rewrite (mer_catWC _ Hx2)//(mer_catWC _ Hy2)//.
    move=> ->->; rewrite mer_cat_cat2; split; f_equal; apply/fmapP => k;
    rewrite !(fnd_cat,mer_catE)/=; case: fndP => //xk; case: fndP => //ke.
      have:= forallP Hy2 [`xk]; rewrite valPE => /eqP->.
      by rewrite minP.(C) compat_type_min_max_WS//; move/mergeable_envP: mye => //.
      by case: fndP => //kx; rewrite minP.(C).
      by case: fndP.
      have:= forallP Hx2 [`xk]; rewrite valPE => /eqP->.
    by rewrite minP.(C) compat_type_min_max_WS//; move/mergeable_envP: mxe => //.
  Qed.
End typechecks_add.

Section tc_subst.

  Fixpoint tc_subst_aux n p (e:env) (s:Sigma) : option env :=
    match n with
    | 0 => Some e
    | n.+1 =>
      if s == [fmap] then Some e
      else if pick (fun x : domf s => typechecks_add p e (val x) s.[valP x]) is Some k then
        if typechecks_add p e (val k) s.[valP k] is Some xx then
            tc_subst_aux n p xx s.[~val k]
        else None
      else None
    end.

  Lemma tc_subst_aux_succ n p e s:
    tc_subst_aux n.+1 p e s = 
      if s == [fmap] then Some e
      else if pick (fun x : domf s => typechecks_add p e (val x) s.[valP x]) is Some k then
        if typechecks_add p e (val k) s.[valP k] is Some xx then
            tc_subst_aux n p xx s.[~val k]
        else None
      else None.
  Proof. by []. Qed.

  Definition tc_subst sP e (s:Sigma) :=
    tc_subst_aux #|` domf s| sP e s.

  Lemma tc_subst_fuel sP e (s:Sigma) n:
    #|` domf s| <= n ->
    tc_subst_aux n sP e s = tc_subst sP e s.
  Proof.
    rewrite/tc_subst.
    elim: n s e => [|n IH] s e.
      by rewrite leqn0 => /eqP/cardfs0_eq => ->//.
    move=> Sn/=; case: eqP; first by move=> ->.
    move=> s0.
    case X: #|` domf s| Sn => [|n']/= Sn.
      by rewrite (fmap_nil (cardfs0_eq X)) in s0.
    case: eqP => // _.
    case: pickP => [[x xP]|//].
    rewrite valPE/=.
    case T: typechecks_add => //[[e' ty]] _.
    have H : #|` domf s.[~ x]| = n'.
      rewrite domf_restrict/= fsetIDAC fsetIid cardfsD X fsetI1 xP cardfs1.
      by destruct n'.
    by rewrite {}IH//H.
  Qed.

  Lemma tc_subst_ind prog (P : env -> Sigma -> option env -> Prop) :
    (forall e, P e fmap0 (Some e)) ->
    (forall e (s:Sigma) x, x \in domf s ->
      (forall k (ks : k \in domf s), ~~ typechecks_add prog e k s.[ks]) ->
      P e s None) ->
    (forall e s k (ks : k \in domf s) e',
      P e' s.[~k] (tc_subst prog e' s.[~k]) ->
      pick ((fun x : domf s => typechecks_add prog e (val x) s.[valP x])) = Some [`ks] ->
      typechecks_add prog e k s.[ks] = Some e' ->
      P e s (tc_subst prog e' s.[~ k])) ->
    forall e s, P e s (tc_subst prog e s).
  Proof.
    move=> H1 H2 H3 e s.
    rewrite /tc_subst.
    have: #|`domf s| <= #|`domf s| by [].
    move: {-1}#|`domf s| => n.
    elim: n e s => [|n IH] e s N /=.
    - by move: N; rewrite leqn0 => /eqP/cardfs0_eq/fmap_nil ->; apply: H1.
    - case: eqP => [->|/eqP sne]; first by apply: H1.
      case Pk: pick => [[x xs]|]; last first.
        case: pickP Pk => // H _.
        move: (snil_exists sne) => [k ks].
        by apply: H2 ks _ => z zs; have:= H [`zs]; rewrite valPE => ->.
      case: pickP (Pk) => //z+[?]; subst.
      rewrite valPE/=.
      case T: typechecks_add => [ex|//] _.
      have N': #|` domf s.[~ x]| <= n.
        by move: N; rewrite (cardfsD1 x) xs domf_rem => /ltnSE.
      have IH' := IH ex s.[~x] N'.
      rewrite (tc_subst_fuel _ _ N') in IH' *.
      by apply: H3 IH' Pk T.
  Qed.

  Ltac elim_tc_subst p e s X := 
    revert X; pattern e, s, (tc_subst p e s); eapply tc_subst_ind;
    clear e s;
    [   have snil := tt;  move=> e
      | have spic := tt; move=> e s x xs P
      | have srec := tt; move=> e s k ks e' IH P T
    ]; 
    intros X => //; auto.

  Tactic Notation "elim_tc_subst" hyp(p) hyp(e) hyp(s) hyp_list(X) := elim_tc_subst p e s X.

  Section chain.
    Inductive chain (p : sigT) : env -> Sigma -> env -> Prop :=
    | chain_nil e : chain e [fmap] e
    | chain_cons e s k (ks : k \in domf s) e' r
        (Tk: typechecks_add p e k s.[ks] = Some e'):
        chain e' s.[~k] r -> chain e s r.

    Lemma coverE_chain p e s r:
      chain p e s r -> tc_coversE (vars_sigma s) e r.
    Proof.
      induction 1.
        by rewrite vars_sigma0; apply: tc_coversE0.
      have K:= coversE_typechecks_add Tk.
      rewrite -(setf_in ks) vars_sigma_set fsetUC (fsetUC _ (vars _)).
      by apply: tc_coversE_trans IHchain.
    Qed.

    Lemma chainP p e s r:
      chain p e s r ->
      forall x (xs : x\in domf s),
      typechecks_add p r x s.[xs] = Some r.
    Proof.
      elim => //{}e{}s{}k{}ks e' res T C IH z zs.
      case: (boolP (k == z)) => [/eqP?|kz]; subst.
        move: (coverE_chain C) => [w? Hw]; subst.
        by rewrite (bool_irrelevance zs ks) (typechecks_addP T).
      have zsk: z \in domf s.[~k] by rewrite domf_rem in_fsetD in_fset1 eq_sym kz.
      by rewrite-(rem_fnd _ zsk)IH.
    Qed.

    Lemma chain_mergeable p e s r:
      chain p e s r ->
      forall x (xs: x \in domf s) r1,
        typechecks_add p e x s.[xs] = Some r1 -> exists k, r = k + r1.
    Proof.
      move=> C x xs r1 T.
      have [w Hw /and4P[Tw1 Tw2 Tw3 Tw4]]:= coverE_chain C.
      have [z Hz /and4P[Tz1 Tz2 Tz3 Tz4]]:= coversE_typechecks_add T.
      subst; have H:= chainP C xs.
      exists w; rewrite catfA; f_equal.
      apply/fmapP => k.
      rewrite fnd_cat; case: (fndP z) => //kz.
      have H1:= fsubsetP Tz1 _ kz.
      have kvs: k \in vars_sigma s.
        move: H1; rewrite !in_fsetU in_fset1.
        case: (boolP (_ \in _)) => kv/=/eqP?; subst.
          by apply/orP; right; apply/fsubsetP/kv/codom_vars_sub_vt.
        by rewrite xs.
      have:= fsubsetP Tw3 _ kvs.
      rewrite domf_cat in_fsetU (negbTE (fdisjointP Tz4 _ kz)) orbF.
      move=> kw; rewrite in_fnd.
      move: (forallP Tw2 [`kw]) (forallP Tz2 [`kz]); rewrite !valPE.
      move=> /eqP->/eqP->; f_equal.
      have M: mergeable_env e (w + e).
        by rewrite mergeable_env_catR// mergeable_env_remR//= mergeable_disj//fdisjoint_sym.
      have:= typechecks_addPKx M T H.
      rewrite mergeable_env_catLRid !remf_id// => /mergeable_envP Hx.
      by rewrite (compat_type_WSE (Hx _ _ _)).
    Qed.

    Lemma chain_extract p e s r z (zs : z \in domf s) ez:
      chain p e s r ->
      typechecks_add p e z s.[zs] = Some ez -> 
      chain p ez s.[~z] r.
    Proof.
      move:ez=>+ H; induction H => //ez.
      case: (boolP (z == k)) => [/eqP?|zk]; subst.
        by rewrite (bool_irrelevance zs ks) Tk => -[<-].
      have zsk: z \in domf s.[~k] by rewrite domf_rem in_fsetD in_fset1 zk.
      have ksz: k \in domf s.[~z] by rewrite domf_rem in_fsetD in_fset1 eq_sym zk.
      move=> T.
      have{IHchain}:= IHchain zsk; rewrite rem_fnd remf_comp fsetUC -remf_comp => {}IH.
      have [{IH}|H1 H2] := typechecks_add_mer_cat _ Tk T; last first.
        by apply: chain_cons (IH _ H2); rewrite rem_fnd.
      have [x Hx]: exists x, x + e' = r.
        by have [??]:= coverE_chain H; subst; eexists.
      have [y Hy]: exists y, r = y + ez.
        apply: chain_mergeable T.
        by apply: chain_cons Tk _.
      subst.
      apply/mergeable_envP => w we' wez.
      by move/fmapP: Hy => /(_ w); rewrite !fnd_cat we' wez !in_fnd => -[->].
    Qed.

    Lemma tc_substP prog old s new:
      reflect (chain prog old s new) (tc_subst prog old s == Some new).
    Proof.
      case: eqP => T; constructor.
        move: T; elim_tc_subst prog old s new.
          by move=> [<-]; constructor.
        by move=> /IH; apply: chain_cons.
      apply/contra_not/T => {T}.
      elim_tc_subst prog old s new.
      - by inversion 1 => //.
      - by inversion 1; subst => //; have:= P _ ks; rewrite//Tk.
      inversion 1; subst => //.
      apply: IH.
      by have:= chain_extract H T.
    Qed.

    Lemma tc_substPN prog old s:
      reflect (forall new, ~ chain prog old s new) (tc_subst prog old s == None).
    Proof.
      case: eqP => T; constructor.
        by move=> new /tc_substP; rewrite T.
      move=> H; case T: tc_subst T => //[new].
      by case: (H new); apply/tc_substP/eqP.
    Qed.

    Lemma chain_cat p old s k new:
      chain p old s new -> chain p (k+new) s (k+new).
    Proof.
      move=> H; elim: H k.
        constructor.
      move=> {}old {}s k ks {}new r T C IH x.
      apply: chain_cons (IH _).
      by have[w-> _]:= coverE_chain C; rewrite catfA (typechecks_addP T).
    Qed.

  End chain.

  Lemma coversE_tc_subst prog s e er:
    tc_subst prog e s = Some er -> tc_coversE (vars_sigma s) e er.
  Proof. by move=> /eqP/tc_substP/coverE_chain. Qed.

  Lemma tc_subst_inP prog e0 s e1:
    tc_subst prog e0 s = Some e1 ->
    forall x (xs : x \in domf s), typechecks_add prog e1 x s.[xs] = Some e1.
  Proof.
    by move=> /eqP/tc_substP/chainP.
  Qed.

  Lemma tc_subst_rem prog key e s e2 (keys : key \in domf s):
    typechecks_add prog e key s.[keys] = Some e2 ->
    tc_subst prog e s = tc_subst prog e2 s.[~key].
  Proof.
    move=> Tk.
    case Te: tc_subst => [e'|]; apply/esym; last first.
      apply/eqP/tc_substPN => new C.
      move/eqP/tc_substPN:Te => H.
      by apply: (H new); apply: chain_cons C.
    apply/eqP/tc_substP.
    move/eqP/tc_substP:Te => H.
    by apply: chain_extract Tk.
  Qed.

  Lemma tc_subst_cat p old s new k:
    tc_subst p old s = Some new -> tc_subst p (k+new) s = Some (k+new).
  Proof. by move=> /eqP/tc_substP/chain_cat H; apply/eqP/tc_substP. Qed.

  Lemma tc_subst0 prog e: tc_subst prog e fmap0 = Some e.
  Proof. apply/eqP/tc_substP; constructor. Qed.

  Lemma tc_subst_in x (s: Sigma) (xs: x \in domf s) p e:
    tc_subst p e s = if pick (fun x : domf s => typechecks_add p e (val x) s.[valP x]) is Some k then
        if typechecks_add p e (val k) s.[valP k] is Some xx then
            tc_subst p xx s.[~val k]
        else None
      else None.
  Proof.
    rewrite{1}/tc_subst.
    rewrite (cardfsD1 x) xs tc_subst_aux_succ.
    case: eqP => [?|_]; subst => //.
    case: pick => //=[[y ys]]; rewrite valPE//=.
    case: typechecks_add => //f.
    rewrite tc_subst_fuel//.
    rewrite domf_rem (cardfsD1 x) (cardfsD1 y (domf s `\ x)).
    rewrite !in_fsetD !in_fset1 eq_sym xs ys !fsetDDl fsetUC.
    case: eqP => //.
  Qed.

  Lemma tc_subst1 prog e key tm:
    tc_subst prog e fmap0.[key <- tm] =
    typechecks_add prog e key tm.
  Proof.
    have KK: key \in domf (fmap0.[key <- tm]).
      by rewrite dom_setf fsetU0 in_fset1.
    rewrite (tc_subst_in KK).
    case: pickP => [[z zs]|/(_ [`KK])].
      have ?: z = key by move: zs; rewrite dom_setf fsetU0 in_fset1 => /eqP.
      subst; rewrite (bool_irrelevance zs KK){zs}.
      rewrite valPE set_fnd [val _]/= remf1_set eqxx empty_rem.
      by case T: typechecks_add.
    by rewrite valPE set_fnd/=; case: typechecks_add.
  Qed.

  Lemma tc_subst_min_max p s n e0 e1:
    fresh (vars_sigma s) <= n ->
    fresh (domf e0) <= n ->
    tc_subst p e0 s = Some e1 ->
    min_maxS (domf e1) 0 n.
  Proof.
    move=> sn en /coversE_tc_subst[?->/andP[H _]].
    by apply/min_maxS0L; rewrite domf_cat freshPU (leq_trans (fresh_subP _) sn).
  Qed.

  Lemma tc_subst_deref prog s t e0 e1 e2 ty:
    tc_subst prog e0 s = Some e1 ->
    typechecks prog e1 t = Some (e2,ty) ->
    exists2 ty', typechecks prog e1 (deref s t) = Some (e2,ty') & 
      compat_type ty ty'.
  Proof.
    move=> /eqP/tc_substP Ch.
    rewrite -(cat0f e1); move: (fmap0) => q.
    elim: t e1 e2 ty q Ch => [p/=|v|f Hf a Ha/=] e1 e2 ty q Ch.
    - by move=> ->; eexists.
    - rewrite typechecks_V deref_V.
      case: fndP => //v1 H.
      have {}H := add_some H.
      have {H}[??] : e2 = q+e1 /\ ty = (q+e1)[`v1] by case: H.
      subst.
      case: fndP => vs; last first.
        by rewrite typechecks_V in_fnd; eexists.
      have:= chainP Ch vs; rewrite/typechecks_add.
      case T: typechecks => [[ex tx]|]//; rewrite/add_var_subst.
      case: fndP => vex.
        case: ifP => //C[?]; subst.
        rewrite (typechecksP _ T) getf_catr; eexists => //.
        by rewrite compat_type_comm -compat_type_WS.
      move=> [?]; subst; exfalso.
      move: (coversE_typechecks T) vex => [x/=-> _].
      by rewrite domf_cat dom_setf fsetUC -fsetUA in_fsetU in_fset1 eqxx.
    - case Tf: typechecks => [[ef [|m tl tr]]|]//.
      have /=[w? _] := coversE_typechecks Tf; subst.
      have {Hf Tf}[tyf -> +] := Hf _ _ _ _ Ch Tf; rewrite compat_type_comm.
      move=>/compat_type_arrP[tf' [tr'[? Cl Cr]]]; subst.
      rewrite catfA.
      case Ta: typechecks => [[ea ta]|].
        case: ifP => //C[??]; subst.
        have {Ha Ta}[tya'-> Ca] := Ha _ _ _ _ Ch Ta.
        rewrite compat_type_comm in Ca.
        rewrite (compat_type_trans Ca (compat_type_trans C _)); last by rewrite compat_type_comm.
        by eexists; rewrite //compat_type_comm.
      case: a Ta {Ha} => //v; rewrite typechecks_V (compat_type_WSE Cl) => +[<-<-].
      rewrite deref_V; case: (fndP s) => vs; last first.
        by rewrite [odflt _ _]/= typechecks_V => ->; eexists; rewrite//compat_type_comm.
      case: fndP => //vq _.
      have:= chainP Ch vs.
      rewrite/typechecks_add; case T: typechecks => [[ev tv]|]//=.
      case: fndP => //vv; last first.
        by move=> [?]; subst; exfalso; move: vq; rewrite !in_fsetU in_fset1 eqxx orbT.
      rewrite compat_type_WS.
      case: ifP => // C [?]; subst; exfalso.
      move: (coverE_chain Ch) vq => [z Hz /and4P[_ _ + _]].
      rewrite fsubUset => /andP[/fsubsetP/(_ _ vs)]; rewrite !in_fsetU.
      by move=> ->; rewrite orbT.
  Qed.

End tc_subst.

Lemma typechecks_disjL prog q t e0 r:
  domf q # vars t ->
  typechecks prog e0 t = Some r -> 
    typechecks prog (q+e0) t = Some (q+r.1,r.2).
Proof.
  elim: t r q e0 => [p/=|v|f Hf a Ha/=] r q e0.
    by case: fndP => //=kP _ [<-]//=.
    rewrite fdisjointX1 /typechecks fnd_cat => vq.
    by case: fndP => //=v0[<-].
  rewrite fdisjointXU => /andP[qf qa].
  case Tf: typechecks =>[[ef [|mode tl tr]]|]//.
  rewrite (Hf (ef, (arr mode tl tr)))//=.
  case Ta: typechecks => [[ea ta]|]//.
    by case: ifP => //cal[<-]/=; rewrite (Ha (ea, ta))//cal.
  case: a qa Ta {Ha} => //v.
  rewrite /typechecks fnd_cat fdisjointX1 => vq + [<-].
  by case: fndP=> //fv; rewrite not_fnd//= setf_catr.
Qed.

Lemma typechecksI prog g q e2t ta:
  typechecks prog g.[& vars q] q = Some (e2t, ta) ->
  typechecks prog g q = Some (g + e2t, ta).
Proof.
  have D: domf g.[\vars q] # vars q.
    by rewrite domf_rem; apply/fdisjointP => x; rewrite in_fsetD => /andP[].
  move=> T.
  have/=:= typechecks_disjL D T; rewrite catfDI => ->.
  have D0: vars q `\` domf e2t = fset0.
    have [w?/and4P[_ _ H2 _]] := coversE_typechecks T.
    apply/fsetP => x; rewrite in_fsetD.
    case: fndP => //=xe2.
    case: (boolP (x \in vars q)) => //xq.
    by have:= fsubsetP H2 _ xq; rewrite (negbTE xe2).
  by rewrite catf_reml D0 remf0.
Qed.

Lemma typechecks_disjR prog q t e0 r:
  domf q # vars t ->
  typechecks prog (q+e0) t = Some r ->
    typechecks prog e0 t = Some (r.1.[\domf q `\` domf e0],r.2).
Proof.
  elim: t r q e0 => [p/=|v|f Hf a Ha/=] r q e0.
    by case: fndP => //=kP _ [<-]//; rewrite -catf_reml remf_all cat0f.
    rewrite fdisjointX1 /typechecks fnd_cat => vq.
    case: fndP => //=v0.
      by move=> [<-];rewrite -catf_reml remf_all cat0f.
    by rewrite not_fnd.
  rewrite fdisjointXU => /andP[qf qa].
  case Tf: typechecks =>[[ef [|mode tl tr]]|]//.
  rewrite {Hf}(Hf (ef, (arr mode tl tr)) q)//=.
  case Ta: typechecks => [[ea ta]|]//.
    case: ifP => //cal[<-].
    have /=[w? /and4P[H1 _ H2 H3]]:= coversE_typechecks Tf; subst.
    rewrite disjoint_catfC// in Ta *.
    rewrite -catfA in Ta.
    have ->: (q + e0 + w).[\ domf q `\` domf e0] = e0 + w.
      apply/fmapP => x; rewrite fnd_rem !fnd_cat in_fsetD.
      case: fndP => //xw.
        by have:= fdisjointP H3 _ xw; rewrite domf_cat in_fsetU => /norP[/negbTE->->].
      by case: fndP => //=xe0; case: fndP.
    rewrite (Ha _ _ _ qa Ta)/= cal; do 2 f_equal.
    apply/fmapP => k; rewrite !fnd_rem !(in_fsetD, in_fsetU).
    case: (boolP (k \in domf w)) => kw/=.
      by have:= fdisjointP H3 _ kw; rewrite domf_cat in_fsetU => /norP[/negbTE->->].
    by rewrite orbF.
  case: a Ta qa {Ha} => //v; rewrite/typechecks fdisjointX1.
  case: fndP => //vef _ vq [?]; subst.
  rewrite !fnd_rem not_fnd// if_same/=.
  do 2 f_equal; apply/fmapP => k.
  rewrite !(fnd_restrict,fnd_set) !in_fsetD in_fsetU in_fset1.
  by case: eqP => //=->{k}; rewrite(negbTE vq) andbF.
Qed.

Lemma typechecks_atomP prog q t e0 e1:
  typechecks_atom prog e0 t = Some e1 -> 
    typechecks_atom prog (q+e1) t = Some (q+e1).
Proof.
  case: t => //=t; case T: typechecks => [[e[[|ty]|]]|]//[<-].
  by rewrite (typechecksP _ T).
Qed.

Lemma coversE_tc_atom p env env' l:
  typechecks_atom p env l = Some env' -> tc_coversE (vars_atom l) env env'.
Proof.
  case: l => //=[[<-]|t]; first by apply: tc_coversE0.
  by case T: typechecks => [[e[[|ty]|]]|]//= [<-]; apply: coversE_typechecks T.
Qed.

Lemma coversE_tc_atoms p env env' l :
  typechecks_atoms p env l = Some env' -> tc_coversE (vars_atoms l) env env'.
Proof.
  elim: l env env' => //=[|x xs IH] env env'.
    by move=> [<-]; exists fmap0; rewrite ?cat0f//tc_covers00.
  case ta: typechecks_atom => [envt|]//=.
  have Tx := coversE_tc_atom ta.
  move=> {}/IH Txs.
  rewrite vars_atoms_cons.
  by apply: tc_coversE_trans Txs.
Qed.

Lemma typechecks_atomsP prog q t e0 e1:
  typechecks_atoms prog e0 t = Some e1 -> 
    typechecks_atoms prog (q+e1) t = Some (q+e1).
Proof.
  elim: t q e0 e1 => //=x xs IH q e0 e1.
  case T: typechecks_atom => [e|]//= T'.
  have [w? _] := coversE_tc_atoms T'; subst.
  by rewrite catfA (typechecks_atomP _ T)/=-catfA (IH _ e)//.
Qed.

Lemma typechecks_mergeable s e t e' ty:
  typechecks s e t = Some (e', ty) -> mergeable_env e e'.
Proof. by move=> /coversE_typechecks[x/=->]; rewrite mergeable_env_catR mergeable_env_remRA//=. Qed.

Lemma typechecks_atom_mergeable s e t e':
  typechecks_atom s e t = Some e' -> mergeable_env e e'.
Proof. by case: t => /=[[->]//|t]; case T: typechecks => //=[[ex[[]|]]]//[<-]; apply: typechecks_mergeable T. Qed.

Lemma typechecks_atoms_mergeable s e t e':
  typechecks_atoms s e t = Some e' -> mergeable_env e e'.
Proof. by move=> /coversE_tc_atoms[x->]; rewrite mergeable_env_catR mergeable_env_remRA//=. Qed.

Lemma typechecks_add_mergeable v s e t e':
  typechecks_add s e v t = Some e' -> mergeable_env e e'.
Proof.
  rewrite/typechecks_add; case T: typechecks => [[ex ty]|]//=.
  case: fndP => //vex.
    by case: ifP => //_ [<-]; rewrite (typechecks_mergeable T).
  move=> [<-]{e'}; rewrite notin_setC// mergeable_env_catR (typechecks_mergeable T) andbT.
  rewrite mergeable_env_remR//mergeable_envC mergeable_env_setL.
  move: (coversE_typechecks T) vex => /=[w-> H].
  by rewrite domf_cat in_fsetU => /norP[vw ve]; rewrite not_fnd.
Qed.

Definition merge_env (t1 t2: option env) :=
  obind (fun x => obind (fun y => if mergeable_env x y then Some (mer_cat x y) else None) t2) t1.

Lemma merge_env_id a: merge_env a a = a.
Proof. by case: a => //= ?; rewrite mergeable_env_refl mer_cat2. Qed.

Fixpoint typechecks_tree sP s e t k : option env :=
match t with
| KO => Some e
| OK => 
  typechecks_atoms sP e (deref_atoms s k)
| Unexplored atom =>
  typechecks_atoms sP e (deref_atoms s (atom :: k))
| And A B0 B =>
  let tA := typechecks_tree sP s e A (B0 ++ k) in
  if success A then merge_env tA (typechecks_tree sP (next_subst s A) e B k)
  else tA (*no need to tc B since in a valid tree, B0 = B when ~~ (success A)*)
| Or None sm B => (typechecks_tree sP sm e B k)
| Or (Some A) sm B =>
  merge_env (typechecks_tree sP s e A k) (typechecks_tree sP sm e B k)
end.

Lemma tc_tree_big_and p s e B k: 
  typechecks_tree p s e (big_and B) k = 
  typechecks_atoms p e (deref_atoms s (B ++ k)).
Proof.
  by rewrite/big_and; case: B => //= + xs; elim: xs e => [|x xs IH] e a//=.
Qed.

Lemma vars_atoms_cat A B: vars_atoms (A ++ B) = vars_atoms A `|` vars_atoms B.
Proof. by elim: A B => //=[|x xs IH] B; rewrite (fset0U,vars_atoms_cons)//IH fsetUA. Qed.

Lemma typecheck_atoms_cat sig env x y:
  typechecks_atoms sig env (x ++ y) = 
    obind (fun env' => typechecks_atoms sig env' y) (typechecks_atoms sig env x).
Proof. by elim: x y env => [|[|t] xs IH] y env//=; case X: typechecks => [[env' [[|ty]|]]|]//=. Qed.

Lemma tc_tree_big_or p s e k x xs: 
  typechecks_tree p s e (big_or x xs) k = 
  merge_env (typechecks_tree p s e (big_and x) k) 
    (typechecks_tree p s e 
      match xs with [::] => KO | (s0,r) :: rs => Or None s0 (big_or r rs) end k).
Proof.
  case: xs => [|[s0 r0] rs]//=.
  rewrite tc_tree_big_and.
  case Txk: typechecks_atoms => [e'|]//=.
  rewrite mergeable_envC (typechecks_atoms_mergeable Txk).
  by have [z-> Hz]:= coversE_tc_atoms Txk; rewrite mer_cat_catLid.
Qed.

From det Require Import mut_excl.

Lemma typechecks_sub sP e n t r:
  fresh (domf e) <= n ->
  fresh (vars t) <= n ->
  typechecks sP e t = Some r ->
  fresh (domf r.1) <= n.
Proof.
  elim: t e r n => [p|v|f Hf a Ha]e r n en/=; only 1,2: by case: fndP => //=> _ [<-].
  rewrite freshPU => /andP[fn an].
  case tf: typechecks => [[ef [[]|m tl tr]]|]//.
  have /= {}Hf := Hf _ _ _ en fn tf.
  case ta: typechecks => [[ea tx]|]//.
    by case: ifP => //ct[<-]; apply: Ha ta.
  case: a {Ha ta} an => //=-[v]; rewrite freshP1 => vn[<-]/=.
  by rewrite freshPU freshP1 vn.
Qed.

Lemma tc_tree_ext sP s e0 e1 t k:
  typechecks_tree sP s e0 t k = Some e1 ->
  exists2 z, z + e0 = e1 & all_weak z /\ domf z # domf e0.
Proof.
  elim_tree t e0 e1 k s => //=.
  - by move=> [->]; exists fmap0; rewrite//= (cat0f,fdisjoint0X)//.
  - by move=>/coversE_tc_atoms[k1-> /and4P[_ W' _ D']]; eexists; rewrite//.
  - case ta: typechecks_atom => //=.
    move: (coversE_tc_atom ta) =>[?-> /and4P[_ W2 _ D2]].
    move=> /coversE_tc_atoms[k1-> /and4P[_ W _ D]]; rewrite !catfA.
    eexists; rewrite//!(all_weak_cat, all_weak_rem)//fdisjointUX D2.
    by move: D; rewrite fdisjointXU => /andP[_ D]; rewrite (fdisjointWl _ D)//fsubsetDl.
  - case ta: typechecks_tree => //=.
    case tb: typechecks_tree => //=.
    case: ifP => //M[?]; subst.
    have [k1 ? [wa da]] := HA _ _ _ _ ta; subst.
    have [k2 ? [wb db]] := HB _ _ _ _ tb; subst.
    have {}M: mergeable_env k1 k2.
      by move: M; rewrite !(@disjoint_catfC _ _ _ e0)// mergeable_env_catLR => /and4P[].
    by rewrite mer_cat_cat2; eexists; rewrite// domf_cat fdisjointUX/= da mer_cat_allW//wa.
  - apply: HB.
  - case ta: typechecks_tree; last by rewrite if_same.
    have {HA}[z m [wa da]] := HA _ _ _ _ ta; subst.
    case: ifP => //=sa; last by move=> [<-]; eexists.
    case tb: typechecks_tree => //=[eb]; case: ifP => //M[<-{e1}].
    have [b ? [wb db]] := HB _ _ _ _ tb; subst; rewrite mer_cat_cat2.
    have: mergeable_env z b.
      by move: M; rewrite !(@disjoint_catfC _ _ _ e0)// mergeable_env_catLR => /and4P[].
    by eexists; rewrite//mer_cat_allW// domf_cat/= wa fdisjointUX da.
Qed.

Lemma tc_tree_mergeable sP s e0 t k e1: 
  typechecks_tree sP s e0 t k = Some e1 -> mergeable_env e0 e1.
Proof. by move=> /tc_tree_ext[?<-]; rewrite mergeable_env_catR mergeable_env_remRA/=. Qed.

Lemma tc_tree_cutl p s e0 A k e1:
  sld_tree A ->
  typechecks_tree p s e0 A k = Some e1 ->
  exists2 e', typechecks_tree p s e0 (cutl A) k = Some e' &
    exists2 z, z + e' = e1 & all_weak z.
Proof.
  elim_tree A s e0 k e1 => //=; only 5: by apply: HB.
  - by move=>_ ->; eexists => //; exists fmap0; rewrite //cat0f.
  - by move=>_ ->; eexists => //; exists fmap0; rewrite //cat0f.
  - case tt: typechecks_atom => //=[e0''] _ Tk.
    eexists => //.
    (* have [k1? /and3P[_ H1 _]] := coversE_tc_subst te0; subst. *)
    have [k2? /and3P[_ H2 _]] := coversE_tc_atom tt; subst.
    have [k3? /and3P[_ H3 _]] := coversE_tc_atoms Tk; subst.
    by rewrite !catfA; eexists; rewrite//all_weak_cat !(all_weak_rem,all_weak_cat)//.
  - move=> /andP[va vb].
    have {}vb: sld_tree B.
      by move/orP: vb => [/eqP->//|/spec_base_or[?[?<-]]]; apply/valid_tree_big_or.
    case TA: typechecks_tree => [eA|]//.
    case TB: typechecks_tree => [eB|]//=.
    case: ifP => //=mab[<-{e1}].
    have mea:= tc_tree_mergeable TA.
    have {HA}[z Hz[a ? wa]] := HA _ _ _ _ va TA; subst.
    have [b ? [wb db]] := tc_tree_ext TB; subst.
    move: mea mab; rewrite !mergeable_env_catR !mergeable_env_catL -andbA.
    move=> /andP[ez' ez] /and4P[zw' zw ze' ze].
    rewrite Hz/= ze; eexists => //.
    rewrite mer_cat_catR//; last by rewrite mergeable_env_catL zw'.
    rewrite mer_cat_catL// catfA; eexists; rewrite//all_weak_cat all_weak_rem//.
  - move=> /andP[va].
    case tA: typechecks_tree => [eA|]/=; last by rewrite if_same.
    case: ifP => [sa vb|sa]/=; last first.
      move=> _ [<-]{e1}.
      have [a ? [wa da]] := tc_tree_ext tA; subst.
      by eexists; eexists => //.
    have {HA}[z Hz[x? wx]] := HA _ _ _ _ va tA; subst.
    rewrite success_cut sa Hz ges_subst_cutl//=.
    case TB: typechecks_tree => //=[e0''].
    case: ifP => //mee[<-{e1}].
    have {HB}[w Hw[y? wy]] := HB _ _ _ _ vb TB; subst.
    move: mee; rewrite mergeable_env_catL !mergeable_env_catR -andbA.
    move=> /and4P[xy xw zy zw].
    rewrite Hw/= zw; eexists => //.
    rewrite mer_cat_catR//; last by rewrite mergeable_env_catL xy.
    rewrite mer_cat_catL//; last by rewrite mergeable_envC.
    by rewrite catfA mer_catC; eexists; rewrite //all_weak_cat all_weak_rem.
Qed.

Lemma typechecks_tree_min_max p k s e0 n A e1:
  fresh (vars_atoms k) <= n ->
  fresh (vars_sigma s) <= n ->
  fresh (domf e0) <= n ->
  fresh (vars_tree A) <= n ->
  typechecks_tree p s e0 A k = Some e1 ->
  min_maxS (domf e1) 0 n.
Proof.
  move=> kn sn en an T.
  apply: min_maxS0L.
  move: an T.
  elim_tree A k s e0 n e1 kn sn en => //=.
  - by move=> + [<-]//.
  - move=> H /coversE_tc_atoms[?->/andP[Hz]].
    rewrite !domf_cat !freshPU (leq_trans (fresh_subP Hz))//.
    have H1 := fresh_subP (vars_atoms_deref s k).
    apply: (leq_trans H1); rewrite freshPU.
    by move: sn; rewrite freshPU => /andP[_ ->].
  - move=> F.
    case Tt: typechecks_atom => //=[e].
    move=> /coversE_tc_atoms[w->/and4P[Hw Hw1 Hw2 Hw3]].
    move: (coversE_tc_atom Tt) => {Tt}[y->/and4P[Hy1 Hy2 Hy3 Hy4]].
    rewrite !domf_cat !freshPU (leq_trans (fresh_subP Hw))//.
      rewrite  (leq_trans (fresh_subP Hy1))//.
      apply: (leq_trans (fresh_subP (vars_atom_deref s t))).
      by move: sn; rewrite !freshPU => /andP[_ ->].
    apply: (leq_trans (fresh_subP (vars_atoms_deref s k))).
    by move: sn; rewrite !freshPU => /andP[_ ->].
  - rewrite 2!freshPU -andbA => /and3P[an bn smn].
    case TA: typechecks_tree => [eA|]//.
    case TB: typechecks_tree => [eB|]//=.
    case: ifP => //M[<-].
    have {}HA := HA _ _ _ _ _ kn sn en an TA.
    have {}HB := HB _ _ _ _ _ kn smn en bn TB.
    by rewrite domf_cat freshPU HA.
  - by rewrite freshPU => /andP[bn smn]; apply: HB.
  - rewrite 2!freshPU -andbA => /and3P[an bn b0n].
    case TA: typechecks_tree => [eA|]//; last by rewrite if_same.
    have bkn: fresh (vars_atoms (B0 ++ k)) <= n by rewrite vars_atoms_cat freshPU b0n.
    have /={}HA := HA _ _ _ _ _ bkn sn en an TA.
    case: ifP => sa; last by move=> [<-].
    case TB: typechecks_tree => //=; case: ifP => //M [<-].
    have {}HB := HB _ _ _ _ _ kn (vars_sigma_next_subst an sn) en bn TB.
    by rewrite domf_cat freshPU HA.
Qed.

Lemma typechecks_sub_id prog t e0 e1:
  vars t `<=` domf e0 ->
  typechecks prog e0 t = Some e1 -> e1.1 = e0.
Proof.
  elim: t e0 e1 => [p|v|f Hf a Ha]/=e0 e1.
  - by case: fndP => // ? _ [<-].
  - by rewrite fsub1set => ve0; rewrite in_fnd => -[<-].
  - rewrite fsubUset => /andP[f0 a0].
    case Tf: typechecks => [[ef [|mode tl tr]]|]//.
    have {}Hf := Hf _ _ f0 Tf; subst.
    case Ta: typechecks => [[ea ta]|]//.
      case: ifP => // C [<-].
      by have /={}Ha := Ha _ _ a0 Ta; subst.
    case: a a0 Ta {Ha} => //=v; rewrite fsub1set => vef.
    by rewrite in_fnd.
Qed.

Lemma typechecks_atom_disj prog q t e0 e1:
  domf q # vars_atom t ->
  typechecks_atom prog e0 t = Some e1 -> 
    typechecks_atom prog (q+e0) t = Some (q+e1).
Proof.
  case: t => [_[<-]//|t/=].
  case T: typechecks => [[e[[|ty]|]]|]//D[<-].
  by rewrite (typechecks_disjL D T).
Qed.

Lemma typechecks_atoms_disj prog q t e0 e1:
  domf q # vars_atoms t ->
  typechecks_atoms prog e0 t = Some e1 -> 
    typechecks_atoms prog (q+e0) t = Some (q+e1).
Proof.
  elim: t q e0 e1 => [|x xs IH] q e0 e1.
    by move=> _ [<-].
  rewrite vars_atoms_cons fdisjointXU => /andP[qx qxs]/=.
  case T: typechecks_atom => [e|]//= T'.
  by rewrite (typechecks_atom_disj _ T)//=(IH _ _ _ _ T').
Qed.

