From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import tree tree_prop ctx tree_vars tree_varsu unif fresh sig_lattice sig_compat valid_tree min_max_disj disj_tree.
From elpi.apps Require Import derive derive.std.
From HB Require Import structures.

Lemma foldl_cons A T F (acc:A) (x:T) xs: foldl F acc (x::xs) = foldl F (F acc x) xs.
Proof. by []. Qed.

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

Definition cincl s1 s2 := compat_type s1 s2 && incl s1 s2.

Lemma cincl_weakr t1 t2: cincl t1 t2 -> cincl t1 (weak t2).
Proof. by rewrite/cincl => /andP[C1 I1]; rewrite compat_type_weak incl_weakr//C1. Qed.

Lemma cincl_weakrR t1 t2: compat_type t1 t2 -> cincl t1 (weak t2).
Proof. by rewrite/cincl => C1; rewrite compat_type_weak C1 compat_type_incl_weak//. Qed.

Lemma cincl_weakeq t1 t2: cincl t1 t2 -> (weak t1) = (weak t2).
Proof. by move=> /andP[/compat_type_weak_eq]. Qed.

Lemma deref_in (s:Sigma) (v:V) (vs : v \in s): idempotent s -> deref s s.[vs] = s.[vs].
Proof. by move=> A; have:= deref2 (Tm_V v) A; rewrite/=in_fnd. Qed.

Lemma cinclR_min C A B: cincl C A -> cincl C B -> cincl C (min A B) .
Proof.
  rewrite/cincl => /andP[cca ica] /andP[ccb icb].
  rewrite inclR_min// andbT.
  apply/compat_type_trans/compat_type_minR => //.
  by apply/compat_type_trans/ccb; rewrite compat_type_comm.
Qed.

Lemma cinclL_min C A B: compat_type A B -> (cincl B C || cincl A C) -> cincl (min A B) C.
Proof.
  move=> cab /orP[]/andP[C1 I1]; rewrite /cincl; apply/andP; split.
    by rewrite compat_type_comm min_comm; apply/compat_type_trans/compat_type_minR; rewrite compat_type_comm.
    by rewrite min_comm inclL_min.
    by rewrite compat_type_comm; apply/compat_type_trans/compat_type_minR; rewrite//compat_type_comm.
  by rewrite inclL_min.
Qed.

Definition env := {fmap V -> S}.

Definition is_env (x : env) := unit.
Lemma is_env_inhab : forall x, is_env x. Proof. exact (fun x => tt). Qed.
Definition env_eqb (x y : env) := x == y.
Lemma env_eqb_correct : forall x, eqb_correct_on env_eqb x. Proof. by move=>??/eqP. Qed.
Lemma env_eqb_refl : forall x, eqb_refl_on env_eqb x. Proof. by move=>?; exact: eqxx. Qed.
Elpi derive.eqbOK.register_axiomx env is_env is_env_inhab env_eqb env_eqb_correct env_eqb_refl.
HB.instance Definition _ : hasDecEq env := Equality.copy env _.

Lemma cincl_trans : transitive cincl.
Proof. by move=> x y z /andP[C1 I1] /andP[C2 I2]; rewrite /cincl (incl_trans I1 I2) (compat_type_trans C1 C2). Qed.

Lemma cincl_refl: reflexive cincl.
Proof. by rewrite /cincl/reflexive => x; rewrite compat_type_refl incl_refl. Qed.

Hint Resolve cincl_refl : core.

Lemma cincl_arr m m' a b a' b':
  cincl (arr m a b) (arr m' a' b') =
    [&& m' == m, (if m == input then cincl a' a else cincl a a') & cincl b b'].
Proof.
  rewrite/cincl/=; case: m; case: m' => //; rewrite incl_arr/= -!andbA; f_equal.
    by apply: compat_type_comm.
    by case: compat_type => //; rewrite andbF.
  by case: compat_type => //=; rewrite andbF.
Qed.

Lemma compat_type_arrP q m a' b':
  reflect (exists a b, 
    [/\ q = arr m a b, compat_type a a' & compat_type b b']) 
  (compat_type q (arr m a' b')).
Proof.
  case: q => [b|m' a b].
    replace (compat_type _ _) with false; last by (case: b => >; case: m).
    by constructor => -[x[y[]]].
  rewrite compat_type_arr.
  case B: (_ && _); constructor.
    by move: B => /and3P[/eqP->H1 H2]; do 3 eexists => //.
  apply/contraFnot/B => -[x[y[[???]]]]; subst.
  by move=> ->; rewrite eqxx.
Qed.

Lemma cincl_arrP q m a' b':
  reflect (exists a b, 
    [/\ q = arr m a b,
      (if m == input then cincl a' a else cincl a a') & cincl b b']) 
  (cincl q (arr m a' b')).
Proof.
  case: q => [b|m' a b].
    replace (cincl _ _) with false; last by (case: b => >; case: m).
    by constructor => -[x[y[]]].
  rewrite cincl_arr.
  case B: (_ && _); constructor.
    by move: B => /and3P[/eqP->H1 H2]; do 4 eexists => //.
  apply/contraFnot/B => -[x[y[[???]]]]; subst.
  by move=> ->; rewrite eqxx.
Qed.

Lemma cincl_is_det_sig a b: cincl a b ->  is_det_sig b ->  is_det_sig a.
Proof.
  elim: a b => //=[|m f Hf a Ha]//=.
    by move=> [|[]]//=[[|[]]|[]]//=.
  case: m => -[|[]]//f' a'; rewrite cincl_arr/= => /andP[] _ /Ha; auto.
Qed.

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

Definition all_weak (e: env) :=
  [forall x: domf e, e.[valP x] == weak e.[valP x]].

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

Lemma all_weak0: all_weak fmap0.
Proof. by apply/forallP => -[]. Qed.

Hint Resolve all_weak0 : core.

Lemma all_weak1 k ty: all_weak [fmap].[k<-weak ty].
Proof.
  apply/forallP => -[x xP]; rewrite valPE ffunE/=; case: fndP => //=.
  by case: ifP => //; rewrite weak2.
Qed.

Lemma all_weak_sub e1 e2: all_weak (e1 + e2) -> (all_weak e1.[\domf e2] * all_weak e2).
Proof.
  move=> H; split; apply/forallP => [[x xP]]; rewrite valPE.
    move: xP (xP); rewrite {1}domf_rem FinmapInE.inE => /andP[xe2 xe1] xP.
    have xe1e2: x \in domf (e1 + e2) by rewrite domf_cat in_fsetU xe1.
    have:= forallP H [`xe1e2]; rewrite valPE getf_catl//.
    move=> H1. set X := _ [`xP]; replace X with (e1.[xe1]) => //.
    by apply/add_some; rewrite/X -!in_fnd fnd_rem (negbTE xe2).
  have xe1e2: x \in domf (e1 + e2) by rewrite domf_cat in_fsetU xP orbT.
  by have:= forallP H [`xe1e2]; rewrite valPE getf_catr//.
Qed.

Lemma all_weak_rem z k: all_weak z -> all_weak z.[\k].
Proof.
  move=> H; apply/forallP => -[x xP]; rewrite valPE.
  move: xP (xP); rewrite {1}domf_rem FinmapInE.inE => /andP[xk xz] xzk.
  have:= forallP H [`xz]; rewrite valPE => H1.
  set X := _ [`xzk]; replace X with (z.[xz]) => //.
  by apply/add_some; rewrite/X -!in_fnd fnd_rem (negbTE xk).
Qed.

Lemma all_weak_cat (a b: env):
  all_weak (a + b) = all_weak a.[\domf b] && all_weak b.
Proof.
  case AW: all_weak; apply/esym.
    by rewrite !(all_weak_sub AW).
  apply/contraFF/AW => /andP[H1 H2].
  apply/forallP => [[x xab]]; rewrite valPE.
  move: xab (xab); rewrite {1}domf_cat in_fsetU.
  case: (boolP (x \in domf b)) => xb; rewrite (orbT,orbF) => xa H.
    by rewrite getf_catr; have:= forallP H2 [`xb]; rewrite valPE.
  have xab: x \in domf a.[\domf b] by rewrite domf_rem FinmapInE.inE xb.
  rewrite getf_catl//; have:= forallP H1 [`xab]; rewrite valPE.
  set X := _ [`xab]; replace X with (a.[xa]) => //.
  by apply/add_some; rewrite/X -!in_fnd fnd_rem (negbTE xb).
Qed.

Definition all_weak_set e k v: all_weak e -> all_weak e.[k<-weak v].
Proof. by move=> H; rewrite cat_set_eq all_weak_cat all_weak_rem//all_weak1. Qed.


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

Definition typechecks_rule sP (r : R) := 
  typechecks_atoms sP fmap0 (call r.(head) :: r.(premises)).

Lemma simpl_typechecks_rule s r : typechecks_rule s r = 
  typechecks_atoms s fmap0 (call r.(head) :: r.(premises)). by []. Qed.

Definition typechecks_rules (s : sigT) (rs: seq R) :=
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
      by rewrite fnd_set eqxx compat_type_weak compat_type_refl.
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

Lemma vars_atoms_deref s tail:
  vars_atoms [seq deref_atom s i  | i <- tail] `<=`
  codom_vars s `|` vars_atoms tail.
Proof.
  elim: tail => //=x xs IH.
  rewrite !vars_atoms_cons fsubUset fsetUA (fsubset_trans IH); last first.
    by rewrite fsetSU//fsubsetUl.
  rewrite andbT; case: x => //=t.
  rewrite (fsubset_trans (vars_tm_deref_sub _ _))//=fsubUset -fsetUA fsubsetUl/=.
  by rewrite fsetUC -fsetUA fsubsetUl.
Qed.

Definition getIL (a b:env) x (H: x \in domf a `&` domf b): x \in domf a.
Proof. by move: H; rewrite in_fset => /andP[]. Defined.

Definition getIR (a b:env) x (H: x \in domf a `&` domf b): x \in domf b.
Proof. by move: H; rewrite in_fset => /andP[]. Defined.

Lemma getILP (a b:env) x (xa: x \in domf a) (xab: x \in domf a `&` domf b):
  a [` getIL xab] = a [`xa].
Proof. by apply/add_some; rewrite -!in_fnd. Qed.

Lemma getIRP (a b:env) x (xa: x \in domf b) (xab: x \in domf a `&` domf b):
  b [` getIR xab] = b [`xa].
Proof. by apply/add_some; rewrite -!in_fnd. Qed.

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

Global Hint Resolve mergeable_env_refl : core.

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

Hint Resolve mergeable_env0x mergeable_envx0 : core.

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
  by case: fndP => k1; case: fndP => k2//; rewrite min_comm.
Qed.

Lemma mer_catA: associative mer_cat.
Proof.
  move=> y x z; apply/fmapP => k.
  rewrite !mer_catE; (do 3 case: fndP) => //kz kx ky.
  by rewrite min_assoc.
Qed.

Lemma mer_cat_disj (a b:env): domf a # domf b -> mer_cat a b = a + b.
Proof.
  move=> ab; apply/fmapP => x; rewrite fnd_cat mer_catE.
  by case: fndP => //xa; case: fndP => ///[dup]; rewrite {1}(negbTE (fdisjointP ab _ xa)).
Qed.

Lemma mer_cat2 x: mer_cat x x = x.
Proof.
  by apply/fmapP => k; rewrite mer_catE; case: fndP => K; rewrite//=min_refl.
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
  by rewrite min_weak_compat//compat_type_comm.
Qed.

Lemma mer_cat_catL x y z:
  mergeable_env x y.[\domf z] -> all_weak y ->
  mer_cat (y+z) x = y + mer_cat z x.
Proof. by move=> M W; rewrite !(mer_catC _ x) mer_cat_catR//. Qed.

Lemma mer_cat_catLid x y:
  mer_cat (x+y) y = x+y.
Proof.
  apply/fmapP => k; rewrite mer_catE fnd_cat.
  by case: fndP => //ky; [rewrite min_refl|case: fndP].
Qed.

Lemma mer_cat_cat2 x y z:
  mer_cat (x+y) (z+y) = mer_cat x z + y.
Proof.
  apply/fmapP => k; rewrite fnd_cat !mer_catE !fnd_cat.
  by case: fndP => //ky; rewrite min_refl.
Qed.

Lemma mer_catWC w k:
  mergeable_env w k -> all_weak w -> mer_cat w k = w + k.
Proof.
  move=> /mergeable_envP M A; apply/fmapP => z.
  rewrite mer_catE fnd_cat;case: fndP => zw; case: fndP => //zk.
  have:= forallP A [`zw]; rewrite valPE => /eqP->.
  rewrite min_comm min_weak_compat//.
Qed.

Lemma mer_cat_allW a b:
  all_weak a -> all_weak b -> all_weak (mer_cat a b).
Proof.
  move=> wa wb; rewrite/mer_cat.
  rewrite all_weak_cat !all_weak_rem//.
  apply/forallP => [[x xb]]; rewrite valPE ffunE valPE/=; apply/eqP.
  have/eqP:= forallP wb [`xb]; rewrite valPE => ->.
  case: fndP => xa; last by rewrite weak2.
  by move/eqP: (forallP wa [`xa]); rewrite valPE => ->; rewrite min_weak2.
Qed.

Definition merge_env (t1 t2: option env) :=
  obind (fun x => obind (fun y => if mergeable_env x y then Some (mer_cat x y) else None) t2) t1.

Lemma merge_env_id a: merge_env a a = a.
Proof. by case: a => //= ?; rewrite mergeable_env_refl mer_cat2. Qed.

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

About montanari_ind.
About list_ind.

Lemma pickProp prog er x (s: Sigma):
  reflect (forall y (ys : y \in domf s),  
    (x <= getV y) \/ (~~ typechecks prog er s.[ys])) 
  ([forall y : domf s,  (x <= getV (fsval y)) || (~~ typechecks prog er s.[valP y])]).
Proof.
  case: forallP => H; constructor.
    move=> y ys.
    have:= H [`ys]; rewrite valPE => /orP[|]/=->; auto.
  move=> H'; apply: H => [[y ys]].
  by have:= H' _ ys; rewrite valPE/= => -[]->; rewrite// orbT.
Qed.

Lemma snil_exists (s: Sigma):
  s != fmap0 -> exists k, k \in domf s.
Proof.
  case: (set0IN (domf s)) => //.
  by move=> /fmap_nil->; rewrite eqxx.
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

Lemma vars_sigma_set s k t:
  vars_sigma s.[k<-t] = vars_sigma s.[~k] `|` (k |` vars t).
Proof.
  rewrite/vars_sigma dom_setf codom_vars_set domf_rem.
  rewrite (fsetUC _ (vars t)) (fsetUC _ (k |` _)) 2!fsetUA.
  rewrite (fsetUC _ (_ `\ _)) fsetUA .
  by rewrite fsetUDr (fsetUC (domf s)) fsetDv fsetD0.
Qed.

Lemma add_var_subst_ext e2 e3 x ty:
  add_var_subst (e2,ty) x = Some e3 ->
  exists2 k, k + e2 = e3 & domf k # domf e2.
Proof.
  rewrite/add_var_subst; case: fndP => xe2.
    by case: ifP => //H[<-]; eexists fmap0; rewrite (cat0f,fdisjoint0X).
  move=> -[<-]; rewrite notin_setC//; eexists => //.
  by rewrite dom_setf fsetU0 fdisjoint1X.
Qed.

Lemma tc_covers_add_var_subst s e1 e2 e3 x ty:
  tc_coversE s e1 e2 ->
  add_var_subst (e2,ty) x = Some e3 ->
  tc_coversE (s `|` [fset x]) e1 e3.
Proof.
  move=> H; rewrite/add_var_subst; case: fndP => xe2.
    case: ifP => //W[<-{e3}].
    by apply: tc_coversE_trans H (tc_coversE1 _).
  by move=> [<-{e3}]; apply: tc_covers_set.
Qed.

Lemma coversE_typechecks_add prog e1 e2 v t:
  typechecks_add prog e1 v t = Some e2 ->
  tc_coversE (vars t `|` [fset v]) e1 e2.
Proof.
  rewrite/typechecks_add.
  case T: typechecks => //[[x ty]] A.
  by have:= tc_covers_add_var_subst (coversE_typechecks T) A.
Qed.

(* Lemma pick_smallestP prog e s x (xs:x \in domf s):
  (forall (y : V) (ys : y  \in domf s),
    getV x <= getV y \/ ~~ typechecks prog e s.[ys]) ->
  typechecks prog e s.[xs] ->
  [pick x : domf s | pick_smallest prog e x ] = Some [`xs].
Proof.
  move=> H Tx; case: pickP => [[y ys]/andP[]|/(_ [`xs])]; last first.
    rewrite/pick_smallest valPE Tx/= => /forallP[] [y ys]; rewrite valPE.
    by have:= H _ ys => -[]->//=; rewrite orbT.
  rewrite !valPE => Ty/forallP.
  have {H}[S|] := H _ ys; last by rewrite Ty.
  move=> /(_ [`xs])/orP[]; last by rewrite valPE Tx.
  move=> /leqABBA/(_ S)/=/getV_inj?; subst.
  by rewrite (bool_irrelevance ys xs).
Qed. *)

Lemma typechecksP prog q t e0 e1 ty:
  typechecks prog e0 t = Some (e1,ty) -> 
    typechecks prog (q+e1) t = Some (q+e1,ty).
Proof.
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
  by rewrite compat_type_weak compat_type_refl.
Qed.

Lemma typechecksP' prog t e0 e1 ty:
  typechecks prog e0 t = Some (e1,ty) -> 
    typechecks prog e1 t = Some (e1,ty).
Proof. by move=> /typechecksP-/(_ fmap0); rewrite cat0f. Qed.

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

Lemma catfDI (C:choiceType) T (m:{fmap C -> T}) q: 
  m.[\q] + m.[&q] = m.
Proof.
  apply/fmapP => k; rewrite fnd_cat fnd_rem fnd_restrict domf_restrict in_fsetI.
  by case: (k\in q) => //=; case: fndP => //.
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

(* Lemma pick_smallestP_disj prog e s x (xs:x \in domf s) q:
  (forall (y : V) (ys : y  \in domf s),
    getV x <= getV y \/ ~~ typechecks prog e s.[ys]) ->
  typechecks prog e s.[xs] -> domf q # vars_sigma s ->
  [pick x : domf s | pick_smallest prog (q + e) x ] = Some [`xs].
Proof.
  move=> H T D.
  case T: typechecks T => //[[e' ty]] _.
  have D': domf q # vars s.[xs].
    by apply/fdisjointWr/D/fsubsetU; rewrite codom_vars_sub_vt orbT.
  case: pickP => [[y ys]/andP[]|/(_ [`xs])]; last first.
    move=> /andP[]; rewrite valPE (typechecks_disjL D' T).
    split => //.
    apply/forallP => [[y ys]]; rewrite valPE/=.
    have := H _ ys; case: leqP => // {}H//[]//.
    apply: contra.
    case T': typechecks => // _.
    have ->// := (typechecks_disjR _ T').
    by apply/fdisjointWr/D/fsubsetU; rewrite codom_vars_sub_vt orbT.
  rewrite valPE/=.
  case T': typechecks => //[[e2 ty2]] _ /pickProp H'.
  have:= H _ ys.
  have:= H' _ xs.
  have D'': domf q # vars s.[ys].
    by apply/fdisjointWr/D/fsubsetU; rewrite codom_vars_sub_vt orbT.
  rewrite (typechecks_disjL D' T)// (typechecks_disjR D'' T').
  move => [{}H|//][|//].
  move=> /(leqABBA H)/getV_inj?; subst.
  by rewrite (bool_irrelevance ys xs).
Qed. *)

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

Lemma coversE_tc_subst prog s e er:
  tc_subst prog e s = Some er -> tc_coversE (vars_sigma s) e er.
Proof.
  elim_tc_subst prog e s er.
    move=> [<-]//; rewrite vars_sigma0.
    apply: tc_coversE0.
  move=> /IH.
  rewrite -{3}(setf_in ks) vars_sigma_set fsetUC (fsetUC _ (vars _)).
  apply/tc_coversE_trans/coversE_typechecks_add/T.
Qed.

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


Lemma tc_subst_inP prog e0 s e1:
  tc_subst prog e0 s = Some e1 ->
  forall x (xs : x \in domf s), typechecks_add prog e1 x s.[xs].
Proof.
  elim_tc_subst prog e0 s e1 => H y ys.
  case: (boolP (y == k)) => [/eqP? {IH}|/negbTE xy]; last first.
    have ysx: y \in domf s.[~k] by rewrite domf_rem in_fsetD in_fset1 xy.
    by have:= IH _ H _ ysx; rewrite rem_fnd.
  subst; rewrite (bool_irrelevance ys ks){ys}.
  have[w->]:= coversE_tc_subst H.
  by rewrite (typechecks_addP T).
Qed.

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
    case: fndP => //=vk; eexists; rewrite //=compat_type_minR//.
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
      move/mergeable_envP: M1 Cl => /(_ _ vk vev); rewrite set_fnd compat_type_weak.
      apply/compat_type_trans.
    have->: mer_cat k ef.[v <- weak tl] = mer_cat k ef.
      apply/fmapP => x; rewrite !mer_catE fnd_set.
      case:eqP => ?; subst => //; rewrite (not_fnd vef) in_fnd min_weak_compat//.
      by rewrite compat_type_comm (compat_type_trans C)//.
    by rewrite C; eexists; rewrite//compat_type_comm.
  suffices->: (mer_cat k ef).[v <- weak tl'] = mer_cat k ef.[v <- weak tl].
    by eexists; rewrite// compat_type_comm.
  apply/fmapP => x.
  rewrite (compat_type_weak_eq Cl) !(fnd_set,mer_catE).
  by case: eqP => //->{x}; rewrite not_fnd.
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
    rewrite/add_var_subst mer_catE (in_fnd vef) -(compat_type_weak_eq C').
    case: fndP => vk; rewrite ifT//.
    apply/compat_type_trans/compat_type_minR => //.
    by move/mergeable_envP: M1 => /(_ _ vk vef); rewrite compat_type_comm.
  move=> [?]; subst.
  have M1': mergeable_env k ef.
    by move: M1; rewrite notin_setC//!mergeable_env_catR => /andP[].
  have [ty'->C'] := typechecksPx M1' T.
  rewrite/add_var_subst mer_catE (not_fnd vef).
  rewrite -(compat_type_weak_eq C').
  case: fndP => //vk.
    have C: compat_type (weak ty) k.[vk].
      have vev: v  \in domf ef.[v <- weak ty] by rewrite dom_setf in_fsetU in_fset1 eqxx.
      by move/mergeable_envP: M1 => /(_ _ vk vev); rewrite set_fnd compat_type_comm.
    have->: mer_cat k ef.[v <- weak ty] = mer_cat k ef.
      apply/fmapP => x; rewrite !mer_catE fnd_set.
      case:eqP => ?; subst => //; rewrite (not_fnd vef) in_fnd min_weak_compat//.
      by rewrite compat_type_weak in C.
    by rewrite C.
  f_equal.
  apply/fmapP => x.
  rewrite (compat_type_weak_eq C') !(fnd_set,mer_catE).
  by case: eqP => //->{x}; rewrite not_fnd.
Qed.

Lemma mergeable_mer_cat e1 e2 e3:
  mergeable_env e1 e2 -> mergeable_env e1 e3 -> mergeable_env e1 (mer_cat e2 e3).
Proof.
  move=> /mergeable_envP e12 /mergeable_envP e13.
  apply/mergeable_envP => x x1 /[dup] + x23.
  rewrite {1}domf_cat in_fsetU orbC.
  case: fndP => x3 x2; simpl in x3; last by rewrite getf_catl.
  rewrite getf_catr ffunE valPE/=; case: fndP => //xe2.
  apply/compat_type_trans/compat_type_minR => //.
  by apply/compat_type_trans/e12; rewrite// compat_type_comm.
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
    by rewrite mergeable_envC mergeable_env_setL in_fnd (compat_type_weak_eq Cl) compat_type_weak compat_type_comm.
  - case: a Ta' Ta {Ha} => //=v; do 2 case: fndP => //=.
    move=> vef vef' [??] _ C [??][??]; subst; rewrite notin_setC// mergeable_env_catL mergeable_env_remL//.
    by rewrite mergeable_env_setL in_fnd -(compat_type_weak_eq Cl) compat_type_weak compat_type_comm.
  case: a Ta' Ta {Ha} => //=v; (do 2 case: fndP => //=) => vef vef' _ _ [??][??]; subst.
  rewrite (notin_setC _ vef) (notin_setC _ vef') mergeable_env_catLR !(mergeable_env_remL,mergeable_env_remR)//=.
    by rewrite mergeable_env_setL not_fnd.
    by rewrite mergeable_envC mergeable_env_setL not_fnd.
  by rewrite mergeable_env_setL fnd_set eqxx !compat_type_weak compat_type_comm.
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
  (do 2 case: fndP) => //v2 v1; repeat case: ifP; rewrite ?compat_type_weak//.
  - by move=> C1 C2[?][?]; subst.
  - move=> C1 [?][?]; subst; rewrite notin_setC//mergeable_env_catR mergeable_env_remR//.
    by rewrite mergeable_envC mergeable_env_setL in_fnd compat_type_weak (compat_type_trans C).
  - move=> C1 [?][?]; subst; rewrite notin_setC//mergeable_env_catL mergeable_env_remL//.
    by rewrite mergeable_env_setL in_fnd compat_type_weak (compat_type_trans _ C1)// compat_type_comm.
  - move=> [?][?]; subst; rewrite (notin_setC _ v1) (notin_setC _ v2).
    rewrite mergeable_env_catLR !(mergeable_env_remL,mergeable_env_remR)//=.
      by rewrite mergeable_env_setL not_fnd.
      by rewrite mergeable_envC mergeable_env_setL not_fnd.
    by rewrite mergeable_env_setL fnd_set eqxx !compat_type_weak compat_type_comm.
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
    by rewrite min_comm min_weak_compat//; move/mergeable_envP: mye => //.
    by case: fndP => //kx; rewrite min_comm.
    by case: fndP.
    have:= forallP Hx2 [`xk]; rewrite valPE => /eqP->.
  by rewrite min_comm min_weak_compat//; move/mergeable_envP: mxe => //.
Qed.

Lemma typechecks_mergeable s e t e' ty:
  typechecks s e t = Some (e', ty) -> mergeable_env e e'.
Proof. by move=> /coversE_typechecks[x/=->]; rewrite mergeable_env_catR mergeable_env_remRA//=. Qed.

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
  move=> /eqP->/eqP->; f_equal; apply/compat_type_weak_eq.
  have M: mergeable_env e (w + e).
    by rewrite mergeable_env_catR// mergeable_env_remR//= mergeable_disj//fdisjoint_sym.
  have:= typechecks_addPKx M T H.
  by rewrite mergeable_env_catLRid !remf_id//compat_type_comm => /mergeable_envP.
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

Lemma chain_tc_subst prog old s new:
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

Lemma chain_tc_substN prog old s:
  reflect (forall new, ~ chain prog old s new) (tc_subst prog old s == None).
Proof.
  case: eqP => T; constructor.
    by move=> new /chain_tc_subst; rewrite T.
  move=> H; case T: tc_subst T => //[new].
  by case: (H new); apply/chain_tc_subst/eqP.
Qed.

Lemma tc_subst_rem prog key e s e2 (keys : key \in domf s):
  typechecks_add prog e key s.[keys] = Some e2 ->
  tc_subst prog e s = tc_subst prog e2 s.[~key].
Proof.
  move=> Tk.
  case Te: tc_subst => [e'|]; apply/esym; last first.
    apply/eqP/chain_tc_substN => new C.
    move/eqP/chain_tc_substN:Te => H.
    by apply: (H new); apply: chain_cons C.
  apply/eqP/chain_tc_subst.
  move/eqP/chain_tc_subst:Te => H.
  by apply: chain_extract Tk.
Qed.

Fixpoint typechecks_tree sP s e t k : option env :=
match t with
| KO => Some e
| OK => 
  if tc_subst sP e s is Some e then typechecks_atoms sP e k
  else None
| Unexplored atom =>
  if tc_subst sP e s is Some e then typechecks_atoms sP e (atom :: k)
  else None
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
  if tc_subst p e s is Some e then typechecks_atoms p e (B ++ k)
  else None.
Proof.
  by rewrite/big_and; case: B => //= + xs; elim: xs e => [|x xs IH] e a//=.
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
  rewrite tc_tree_big_and; case TS: tc_subst => [e'|]//.
  case Txk: typechecks_atoms => [e''|]//=.
  have [w? Hw]:= coversE_tc_subst TS.
  have [z? Hz]:= coversE_tc_atoms Txk; subst.
  by rewrite catfA mergeable_env_catL mergeable_env_remLA//mergeable_env_refl mer_cat_catLid.
Qed.

From det Require Import mut_excl.

Lemma mergeable_extLR (e e': env):
  (exists k, (e = k + e' \/ e' = k + e)) ->
  mergeable_env e e'.
Proof.
  move=> [k[->{e}|->{e'}]]; first rewrite mergeable_envC.
  all: by rewrite mergeable_env_catR mergeable_env_remRA/=.
Qed.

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

Lemma tc_tree_ext sP s e0 e1 t k:
  typechecks_tree sP s e0 t k = Some e1 ->
  exists2 z, z + e0 = e1 & all_weak z.
Proof.
  elim_tree t e0 e1 k s => //=.
  - by move=> [->]; exists fmap0; rewrite// cat0f.
  - case T: tc_subst => //[e0'].
    move: (coversE_tc_subst T) => [?-> /and3P[_ W _]] /coversE_tc_atoms[k1-> /and3P[_ W' _]].
    by rewrite catfA; eexists; rewrite//all_weak_cat all_weak_rem.
  - case ts: tc_subst => //[e0'].
    case ta: typechecks_atom => //=.
    move: (coversE_tc_subst ts) (coversE_tc_atom ta) => [?-> /and3P[_ W1 _]][?-> /and3P[_ W2 _]].
    by move=> /coversE_tc_atoms[k1-> /and3P[_ W _]]; rewrite !catfA; eexists; rewrite//!(all_weak_cat, all_weak_rem)//.
  - case ta: typechecks_tree => //=.
    case tb: typechecks_tree => //=.
    case: ifP => //M[?]; subst.
    have [k1 ? wa] := HA _ _ _ _ ta; subst.
    have [k2 ? wb] := HB _ _ _ _ tb; subst.
    by rewrite mer_cat_cat2; eexists; rewrite// mer_cat_allW.
  - apply: HB.
  - case ta: typechecks_tree; last by rewrite if_same.
    have {HA}[?? wa] := HA _ _ _ _ ta; subst.
    case: ifP => //=sa; last by move=> [<-]; eexists.
    case tb: typechecks_tree => //=; case: ifP => //M[<-{e1}].
    have [z<- wz] := HB _ _ _ _ tb; rewrite mer_cat_cat2.
    by eexists; rewrite//mer_cat_allW.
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
  - case te0: tc_subst => //[e0'] _.
    case tt: typechecks_atom => //=[e0''] Tk.
    eexists => //.
    have [k1? /and3P[_ H1 _]] := coversE_tc_subst te0; subst.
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
    have {HA}[z Hz[z' ? wz']] := HA _ _ _ _ va TA; subst.
    have [w ? Ww] := tc_tree_ext TB; subst.
    move: mea mab; rewrite !mergeable_env_catR !mergeable_env_catL -andbA.
    move=> /andP[ez' ez] /and4P[zw' zw ze' ze].
    rewrite Hz/= ze; eexists => //.
    rewrite mer_cat_catR//; last by rewrite mergeable_env_catL zw'.
    by rewrite mer_cat_catL// catfA; eexists; rewrite//all_weak_cat all_weak_rem.
  - move=> /andP[va].
    case tA: typechecks_tree => [eA|]/=; last by rewrite if_same.
    case: ifP => [sa vb|sa]/=; last first.
      move=> _ [<-]{e1}.
      eexists => //; apply: tc_tree_ext tA.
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
  - case t: tc_subst => // _; move: t => /coversE_tc_subst[?->/andP[Hx _]].
    move=> /coversE_tc_atoms[?->/andP[Hz]].
    rewrite !domf_cat !freshPU (leq_trans (fresh_subP _) kn)//.
    by rewrite (leq_trans (fresh_subP _) sn)//.
  - move=> F.
    case T: tc_subst => //=.
    case Tt: typechecks_atom => //=.
    move=> /coversE_tc_atoms[?->/andP[Hx _]].
    move: (coversE_tc_atom Tt) => {Tt}[?->/andP[Hy _]].
    move: (coversE_tc_subst T) => {T}[?->/andP[Hw _]].
    by rewrite !domf_cat !freshPU (leq_trans (fresh_subP _) kn)// (leq_trans (fresh_subP Hw) sn)// (leq_trans (fresh_subP _) F)//.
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

Lemma tc_subst_min_max p s n e0 e1:
  fresh (vars_sigma s) <= n ->
  fresh (domf e0) <= n ->
  tc_subst p e0 s = Some e1 ->
  min_maxS (domf e1) 0 n.
Proof.
  move=> sn en /coversE_tc_subst[?->/andP[H _]].
  by apply/min_maxS0L; rewrite domf_cat freshPU (leq_trans (fresh_subP _) sn).
Qed.

Lemma typechecks_atomP prog q t e0 e1:
  typechecks_atom prog e0 t = Some e1 -> 
    typechecks_atom prog (q+e1) t = Some (q+e1).
Proof.
  case: t => //=t; case T: typechecks => [[e[[|ty]|]]|]//[<-].
  by rewrite (typechecksP _ T).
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

Lemma tc_subst0 prog e:
  tc_subst prog e fmap0 = Some e.
Proof. by rewrite/tc_subst cardfs0/=. Qed.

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

(* Lemma xxx prog e0 x s q (xs: x \in domf s) (xsq: x \in domf s.[&q]):
  [pick x0 : domf s | pick_smallest prog e0 x0 ] = Some [`xs] ->
  [pick x0 : domf s.[&q] | pick_smallest prog e0 x0 ] = Some [`xsq].
Proof.
  have xq: x \in q by move: xsq; rewrite domf_restrict in_fsetI xs andbT.
  have HH: s.[& q] [` xsq] = s.[xs] by apply/add_some; rewrite -!in_fnd fnd_restrict xq.
  case: pickP => [[y ys]|//].
  move=> /andP[++][?]; subst.
  rewrite (bool_irrelevance ys xs){ys} valPE => Tx /pickProp Mx.
  case: pickP => [[y ysq]|/(_ [`xsq])]; last first.
    rewrite/pick_smallest valPE HH Tx.
    move=> /pickProp[y ysq].
    have yq: y \in q by move: ysq; rewrite domf_restrict in_fsetI => /andP[].
    have ys: y \in domf s by move: ysq; rewrite domf_restrict in_fsetI => /andP[].
    by have ->: s.[& q] [` ysq] = s.[ys] by apply/add_some; rewrite -!in_fnd fnd_restrict yq.
  move=> /andP[+/pickProp My]; rewrite valPE.
  have yq: y \in q by move: ysq{My}; rewrite domf_restrict in_fsetI => /andP[].
  have ys: y \in domf s by move: ysq{My}; rewrite domf_restrict in_fsetI => /andP[].
  have ->: s.[& q] [` ysq] = s.[ys] by apply/add_some; rewrite -!in_fnd fnd_restrict yq.
  move=> Ty; move: (Mx _ ys) (My _ xsq); rewrite HH Tx Ty.
  move=> /=[xsE|//][ysE|//].
  have ? := getV_inj (leqABBA ysE xsE); subst.
  by rewrite (bool_irrelevance ysq xsq).
Qed.

Lemma yyy prog e0 x s q (xs: x \in domf s) (xsq: x \in domf s.[\q]):
  [pick x0 : domf s | pick_smallest prog e0 x0 ] = Some [`xs] ->
  [pick x0 : domf s.[\q] | pick_smallest prog e0 x0 ] = Some [`xsq].
Proof.
  by move=> /xxx->//.
Qed.

Lemma pick_smallestF prog s e0 q:
  [pick k : domf s.[\q] | pick_smallest prog e0 k ] ->
  [pick k : domf s.[&q] | pick_smallest prog e0 k ] ->
  [pick k : domf s | pick_smallest prog e0 k ].
Proof.
  case: pickP => //[[x xsq] /andP[Tx /pickProp Px]] _.
  case: pickP => //[[y ysq] /andP[Ty /pickProp Py]] _.
  rewrite !valPE in Tx Ty.
  case: pickP => //.
  move: (xsq); rewrite domf_rem in_fsetD => /andP[xq xs].
  move: (ysq); rewrite domf_restrict in_fsetI => /andP[yq ys].
  case: (boolP (getV x <= getV y)) => H.
    move=> /(_ [`xs])/negP[]; apply/andP; split.
      move: Tx; rewrite valPE.
      have->//: s.[\q][`xsq] = s.[xs].
      by apply/add_some; rewrite -!in_fnd fnd_rem (negbTE xq).
    apply/pickProp => z zs.
    case: (boolP (z \in q)) => zq.
      have zsq: z \in domf s.[&q] by rewrite domf_restrict in_fsetI zq.
      have {Py}[Py|Py] := Py _ zsq; [left|right].
        by apply/leq_trans/Py.
      apply/contra/Py.
      have->//: s.[&q][`zsq] = s.[zs].
      by apply/add_some; rewrite -!in_fnd fnd_restrict zq.
    have zsq: z \in domf s.[\q] by rewrite domf_rem in_fsetD zq.
    have {Px}[Px|Px] := Px _ zsq; [left|right].
      by apply/leq_trans/Px.
    apply/contra/Px.
    have->//: s.[\q][`zsq] = s.[zs].
    by apply/add_some; rewrite -!in_fnd fnd_rem (negbTE zq).
  move=> /(_ [`ys])/negP[]; apply/andP; split.
    move: Ty; rewrite valPE.
    have->//: s.[&q][`ysq] = s.[ys].
    by apply/add_some; rewrite -!in_fnd fnd_restrict yq.
  rewrite -ltnNge in H; apply ltnW in H.
  apply/pickProp => z zs.
  case: (boolP (z \in q)) => zq.
    have zsq: z \in domf s.[&q] by rewrite domf_restrict in_fsetI zq.
    have {Py}[Py|Py] := Py _ zsq; [left|right].
      by apply/leq_trans/Py.
    apply/contra/Py.
    have->//: s.[&q][`zsq] = s.[zs].
    by apply/add_some; rewrite -!in_fnd fnd_restrict zq.
  have zsq: z \in domf s.[\q] by rewrite domf_rem in_fsetD zq.
  have {Px}[Px|Px] := Px _ zsq; [left|right].
    by apply/leq_trans/Px.
  apply/contra/Px.
  have->//: s.[\q][`zsq] = s.[zs].
  by apply/add_some; rewrite -!in_fnd fnd_rem (negbTE zq).
Qed. *)

(* Lemma xxxP prog e0 s q:
  [pick x0 : domf s.[&q] | pick_smallest prog e0 x0 ] ->
  [pick x0 : domf s | pick_smallest prog e0 x0 ].
Proof.
  move=> PI.
  case PD: (isSome [pick k : domf s.[\q] | pick_smallest prog e0 k ]).
    by have:= pick_smallestF PD PI.
  case: pickP PI => //[[x xI]] PI _.
  case: (boolP [exists x: domf s.[\q], (pick_smallest prog e0 x)]).
    by move=> /existsP[z P]; case: pickP PD => ///(_ z); rewrite P.
  move=> /existsPn {}PD.
  suffices: exists x: domf s, pick_smallest prog e0 x.
    by move=> [z P]; case: pickP => ///(_ z); rewrite P.
  
  have xs: x \in domf s by move: xI{PI}; rewrite domf_restrict in_fsetI => /andP[].
  exists [`xs]; move: PI; rewrite/pick_smallest !valPE [val _]/= restrict_fnd.
  move=> /andP[-> PI]; apply/forallP => [[z zs]]; rewrite valPE/=.
  case: (boolP (z \in q)) => zq.
    have zsq: z \in domf s.[&q] by rewrite domf_restrict in_fsetI zq.
    by have:= forallP PI [`zsq]; rewrite //valPE restrict_fnd.
  have zsq: z \in domf s.[\q] by rewrite domf_rem in_fsetD zq.
  have:= PD [`zsq]; rewrite/pick_smallest valPE rem_fnd negb_and [val _]/=.
  case: (boolP (typechecks prog e0 s.[zs])); rewrite !(orbT,orbF,orFb)//.
  move=> Tz; apply/contraNT; rewrite leqNgt => /negbNE/ltnW zx.
  apply/forallP => [[k ksq]]; rewrite valPE rem_fnd.
    by move: ksq; rewrite domf_rem in_fsetD => /andP[].
  move=> ks/=.

  have:= PD [`ksq]; rewrite /pick_smallest valPE.
  Search (~~ ~~ _).

  Search (~~ _ -> _).


  rewrite restrict_fnd => /andP[Tx /pickProp PI] _.
  case: pickP => ///(_ [`xs])/negP[]; rewrite /pick_smallest valPE Tx [val _]/=.
  apply/pickProp => y ys.
  case: (boolP (y \in q)) => yq.
    have ysq: y \in domf s.[&q] by rewrite domf_restrict in_fsetI yq.
    by have:= PI _ ysq; rewrite //restrict_fnd.
  case: pickP PD => //=.
  have yD: y \in domf s.[\q] by rewrite domf_rem in_fsetD yq.
  move=>/[dup] H /(_ [`yD]); rewrite /pick_smallest valPE rem_fnd [val _]/=.
  move=> /negbT/nandP; case Ty: (isSome _); last by auto.
  move=> []///forallPn[[z zsq]]; rewrite valPE rem_fnd.
    by move: zsq; rewrite domf_rem in_fsetD => /andP[].
  move=> zs/=/norP; rewrite -ltnNge => -[/ltnW zy /negbNE Tz].


  move=> PI.
  case PD: (isSome [pick k : domf s.[\q] | pick_smallest prog e0 k ]).
    by have:= pick_smallestF PD PI.
  case: pickP PI => //[[x xI]]; rewrite{1}/pick_smallest valPE [val _]/=.
  have xs: x \in domf s by move: xI; rewrite domf_restrict in_fsetI => /andP[].
  rewrite restrict_fnd => /andP[Tx /pickProp PI] _.
  case: pickP => ///(_ [`xs])/negP[]; rewrite /pick_smallest valPE Tx [val _]/=.
  apply/pickProp => y ys.
  case: (boolP (y \in q)) => yq.
    have ysq: y \in domf s.[&q] by rewrite domf_restrict in_fsetI yq.
    by have:= PI _ ysq; rewrite //restrict_fnd.
  case: pickP PD => //=.
  have yD: y \in domf s.[\q] by rewrite domf_rem in_fsetD yq.
  move=>/[dup] H /(_ [`yD]); rewrite /pick_smallest valPE rem_fnd [val _]/=.
  move=> /negbT/nandP; case Ty: (isSome _); last by auto.
  move=> []///forallPn[[z zsq]]; rewrite valPE rem_fnd.
    by move: zsq; rewrite domf_rem in_fsetD => /andP[].
  move=> zs/=/norP; rewrite -ltnNge => -[/ltnW zy /negbNE Tz].
  
  
  
Qed. *)



Lemma tc_subst_DI prog s q e0 e1 e2:
  tc_subst prog e0 s.[&q] = Some e1 ->
  tc_subst prog e1 s.[\q] = Some e2 ->
  tc_subst prog e0 s = Some e2.
Proof.
  remember s.[&q] as sq eqn:Hsq.
  elim_tc_subst prog e0 sq s q e1 e2 Hsq; subst.
    move=> [<-{e1}]; have->//: s.[\q] = s.
    by rewrite -{3}(catfDI s q) -Hsq catf0.
  rename ks into ksq.
  move=> T1.
  have: (s.[& q]).[~ k] = (s.[~ k].[&q]).
    by apply/fmapP => x; rewrite !(fnd_rem,fnd_restrict) in_fset1; case: eqP; rewrite//if_same.
  move=> H.
  have->: s.[\ q] = s.[~k].[\q].
    rewrite remf_comp; f_equal; f_equal; apply/esym/fsetUidPr; move: ksq {P T}.
    by rewrite domf_restrict in_fsetI fsub1set => /andP[].
  move=> T2; have{}IH := IH _ _ _ _ H T1 T2.
  have xs: k\in domf s by move: ksq{P T}; rewrite domf_restrict in_fsetI => /andP[].
  rewrite restrict_fnd in T.
  by rewrite (tc_subst_rem T).
Qed.

(* Lemma tc_substP prog q s e0 e1:
  tc_subst prog e0 s = Some e1 -> 
    tc_subst prog (q+e1) s = Some (q+e1).
Proof.
  move=> /eqP/chain_tc_subst H.
  apply/eqP/chain_tc_subst.
  
Qed. *)

(* Lemma tc_treeP prog s e t l e' q:
  typechecks_tree prog s e t l = Some e' ->
  typechecks_tree prog s (q+e') t l = Some (q+e').
Proof.
  elim_tree t s q e e' l => /=.
  - case T: tc_subst => [ez|]//Tez.
    have [w Hw _]:= coversE_tc_atoms Tez; subst.
    by rewrite catfA (tc_substP _ T) -catfA (typechecks_atomsP _ Tez).
  - case T: tc_subst => [ez|]//.
    case TA: typechecks_atom => [e1/=|//] Tl.
    have [w Hw _]:= coversE_tc_atom TA; subst.
    have [z Hz _]:= coversE_tc_atoms Tl; subst.
    rewrite !catfA (tc_substP _ T) -catfA (typechecks_atomP _ TA) -catfA/=.
    by rewrite (typechecks_atomsP _ Tl).
  - case TA: typechecks_tree => [e1/=|//].
    case TB: typechecks_tree => [e2/=|//].
    case: ifP => M// [?]; subst.
    have:= HA _ _ _ _ _ TA.

    rewrite {1}(mergeable_env_catC M) !catfA (HA _ _ e) //(HB _ _ e)//.
    rewrite -!catfA (mergeable_env_catC M).
    by rewrite /= mergeable_env_refl catf2.
  - by apply: HB.
  - case: ifP => sa; last by apply: HA.
    case TA: typechecks_tree => [e1|]//=.
    case TB: typechecks_tree => [e2|]//=.
    case: ifP => //M[<-]{e'}.
    rewrite {1}(mergeable_env_catC M) !catfA (HA _ _ e)// (HB _ _ e)//.
    by rewrite -!catfA (mergeable_env_catC M)/=mergeable_env_refl catf2.
Qed. *)

(* Lemma tc_substP' prog s e0 e1:
  tc_subst prog e0 s = Some e1 -> tc_subst prog e1 s = Some e1.
Proof. by move=> /tc_substP-/(_ fmap0); rewrite cat0f. Qed. *)

(* Lemma typechecks_disj_rem prog q t e0 r k:
  domf q # vars t ->
  typechecks prog e0 t = Some r -> 
    typechecks prog (q+r.1.[\k]+e0) t = Some (q+r.1,r.2).
Proof.
  elim: t r q e0 k => [p/=|v|f Hf a Ha/=] r q e0 k.
    by case: fndP => //=kP _ [<-]//=;rewrite -catfA (@sub_cat _ _ _ e0)// domf_rem fsubDset fsubsetUr.
    rewrite fdisjointX1 /typechecks fnd_cat => vq; case: fndP => //=v0[<-]/=.
    by rewrite -catfA (@sub_cat _ _ _ e0)// domf_rem fsubDset fsubsetUr.
  rewrite fdisjointXU => /andP[qf qa].
  case Tf: typechecks =>[[ef [|mode tl tr]]|]//.
  case Ta: typechecks => [ta|]//.
    rewrite push.
    case: ifP => //cal[<-]/=.
    have:= Hf ta q e0 k qf.
     rewrite (Ha (ea, ta))//cal.
  case: a qa Ta {Ha} => //v.
  rewrite /typechecks fnd_cat fdisjointX1 => vq + [<-].
  by case: fndP=> //fv; rewrite not_fnd//= setf_catr.
Qed. *)

Lemma typechecks_cat prog q t e0 r1 r2:
  all_weak q ->
  typechecks prog e0 t = Some r1 -> 
    typechecks prog (q+e0) t = Some r2 ->
      (prod (r2.1 = q + r1.1) (r1.2 = r2.2)).
Proof.
  elim: t r1 r2 q e0 => [p/=|v|f Hf a Ha/=] r1 r2 q e0 wq.
    by case: fndP => //=pP[<-][<-]//.
    by rewrite/typechecks fnd_cat; case: fndP => //ve0[<-][<-]//.
  case Tf: typechecks =>[[ef [|mode tl tr]]|]//.
  case Tf': (typechecks _ _ f) =>[[ef' [|mode' tl' tr']]|]//.
  have /=[?[???]] := Hf _ _ _ _ wq Tf Tf'; subst.
  case Ta: typechecks =>[[ea ta]|]//; case Ta': (typechecks _ _ a) =>[[ea' ta']|]//=.
  - (do 2 case: ifP => //); move=> C1 C2[<-][<-]//=.
    by have /= [|??] := (Ha _ _ _ _ _ Ta Ta'); subst.
  - case: ifP => //C[<-]; case: a Ta Ta' {Ha} => //v.
    rewrite/typechecks fnd_cat; case: fndP => //.
  - case: ifP => C //= + [<-]/=; case: a Ta Ta' {Ha} => //v.
    rewrite/typechecks fnd_cat; case: fndP => //=vef.
    case: fndP => //vq _ [??][?]; subst; rewrite//=.
    rewrite -{1}(setf_in vq) catf_setl (negbTE vef) catf_setr.
    have:= forallP wq [`vq]; rewrite valPE => /eqP->.
    by rewrite (compat_type_weak_eq C).
  - case: a Ta Ta' {Ha} => //v.
    rewrite /typechecks fnd_cat => ++[<-][<-]/=.
    case: fndP => //vef; case: fndP => //=vq _ _.
    by rewrite setf_catr.
Qed.

Lemma typechecks_rem_aux prog q t e0 r:
  typechecks prog e0 t = Some r -> 
    typechecks prog (r.1.[\q]+e0) t = Some (r.1,r.2).
Proof.
  elim: t r q e0 => [p/=|v|f Hf a Ha/=] r q e0.
    by case: fndP => //=kP [<-]//=; rewrite sub_cat//domf_rem fsubDset fsubsetUr.
    rewrite/typechecks fnd_cat fnd_rem; case: fndP => //=ve0[<-]/=.
    by rewrite sub_cat// domf_rem fsubDset fsubsetUr.
  case Tf: typechecks =>[[ef [|mode tl tr]]|]//.
  have/={}Hf := Hf _ q _ Tf.
  case Ta: typechecks => [[ea ta]|]//=.
    case: ifP => //C[<-{r}]/=.
    have HH : domf (ea.[\vars f `|` q]) # vars f.
      rewrite domf_rem .
      apply/fdisjointWl/fdisjoint_rem/(domf ea)/fsubsetP => x.
      by rewrite !in_fsetD in_fsetU => /andP[/norP[->]].
    have/= := typechecks_disjL HH Hf.
    rewrite catfA -{1}remf_comp -remf_cat.
    replace (_ + ef) with ea; last first.
      have /=[w? /and4P[H1 _ H2 H3]] := coversE_typechecks Ta; subst.
      rewrite remf_cat -catfA (@sub_cat _ _ (ef.[\ _])); last by rewrite domf_rem fsubDset fsubsetUr.
      apply/fmapP => k; rewrite !fnd_cat fnd_rem.
      case: fndP => //kef; case: ifP => //=kvf; rewrite not_fnd//.
      have /=[z? /and4P[Hx _ Hy Hz]] := coversE_typechecks Tf; subst.
      have:= fsubsetP Hy _ kvf.
      by apply/fdisjointP_sym.
    by move=> ->; have/= := Ha _ _ _ Ta; move=>->; rewrite C.
  case: a Ta {Ha} => //=v; case: fndP => vf//= _[<-{r}].
  rewrite/fst/snd.
  have Hx : domf fmap0.[v <- weak tl].[\q] # vars f.
    rewrite domf_rem dom_setf fsetU0.
    apply/fdisjointP => x; rewrite in_fsetD in_fset1 => /andP[xq/eqP?]; subst.
    apply/contra/vf/fsubsetP.
    by have /=[z? /and4P[]] := coversE_typechecks Tf.
  have := typechecks_disjL Hx Hf.
  rewrite/fst/snd catfA -remf_cat -notin_setC//.
  move=> ->; rewrite fnd_cat fnd_rem (negbTE vf) fnd_set eqxx.
  case: ifP => vq; rewrite/omap/obind/oapp.
    do 2 f_equal.
    apply/fmapP => key; rewrite !fnd_set !fnd_cat fnd_rem fnd_set.
    case: fndP => //kef; rewrite not_fnd//.
    by case: eqP => //=; rewrite if_same.
  rewrite compat_type_weak compat_type_refl; do 3 f_equal.
  rewrite remf_set vq empty_rem -notin_setC//.
Qed.

Lemma vars_sigma_rem_sub s x:
  vars_sigma s.[~ x] `<=` vars_sigma s .
Proof.
  rewrite fsubUset /vars_sigma domf_rem fsubDset (fsetUC (domf s)) fsetUA fsubsetUr/=.
  by rewrite (fsubset_trans (codom_vars_sub _ _) (fsubsetUl _ _)).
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

(* Lemma tc_subst_disj prog q (s:Sigma) e0 e1:
  (* idempotent s -> *)
  tc_subst prog e0 s = Some (e1) -> 
    domf q # vars_sigma s ->
      tc_subst prog (q+e0) s = Some (q+e1).
Proof.
  elim_tc_subst prog e0 s e1.
    by move=> [->]//.
  rewrite (tc_subst_in xs) (pick_smallestP Pk (isSomeP T)) valPE T A.
  move=> H D.
  have D': domf q # vars_sigma s.[~x].
    apply/fdisjointWr/D/vars_sigma_rem_sub.
  have {}IH := IH _ H D'.
  have Dq: domf q # vars s.[xs].
    by apply/fdisjointWr/D/fsubsetU; rewrite codom_vars_sub_vt orbT.
  rewrite (tc_subst_in xs) (pick_smallestP_disj Pk (isSomeP T))// valPE.
  rewrite (typechecks_disjL Dq T).
  move: A.
  rewrite/add_var_subst/fst/snd [val _]/=.
  rewrite fnd_cat; case: fndP => //xex.
    by case: ifP => //C [?]; subst.
  move=> [?]; subst.
  have xq: x \notin domf q.
    by move: D; rewrite fdisjointXU => /andP[/fdisjointP_sym/(_ _ xs)].
  by rewrite not_fnd// setf_catr.
Qed. *)

(* Print Assumptions tc_subst_disj. *)

(* Lemma tc_subst_derefkv prog e v t t1 (ve: v \in domf e):
  vars t `<=` domf e ->
  tc_subst prog e fmap0.[v <- t] ->
  if typechecks prog e (derefkv v t t1) is Some x then
    if typechecks prog e t1 is Some y then
      x.1 = y.1 /\ compat_type x.2 y.2
    else False
  else typechecks prog e t1 = None.
Proof.
  rewrite tc_subst1; case T: typechecks => //[[ez tz]] te A.
  rewrite/derefkv.
  have /=? := typechecks_sub_id te T; subst.
  move: A; rewrite/= in_fnd compat_type_weak; case: ifP => // C _.
  elim: t1 e te ve C T => [p/=|v'|f Hf a Ha/=] e te ve C T.
    by case: fndP => //.
    rewrite deref_V fnd_set not_fnd//=; case: eqP => //=.
      by move=> ->{v'}; rewrite T in_fnd/=.
    by move=> H; case: fndP => //.
  have {Hf}:= Hf _ te ve C T.
  case Tdf: typechecks => [[edf tdf]|]; last by move=> ->.
  case Tf: typechecks => [[ef tf]|]//=[? C']; subst.
  case: tdf Tdf C' => [b|m tl tr].
    by case: tf Tf => [b'|]//; first by destruct b.
  rewrite compat_type_comm.
  move=> Tdf /compat_type_arrP [tl' [tr' [? Cl Cr]]]; subst.
  have /=[w Hw /and4P[_ _ S _]] := coversE_typechecks Tf.
  have [vef tef] : v \in domf ef /\ vars t `<=` domf ef.
    by rewrite Hw domf_cat in_fsetU ve orbT fsubsetU//te orbT.
  have [Cf Tcf]: compat_type tz ef.[vef] /\ typechecks prog ef t = Some (ef, tz).
    by subst; rewrite // (typechecksP _ T) getf_catr.
  have:= Ha ef tef vef Cf Tcf.
  move=> //.
  case Tda: typechecks => [[eda tda]|]; last move=> ->.
    case Ta: typechecks => [[ea ta]|]//=[? C']; subst.
    have->: compat_type tda tl = compat_type ta tl'.
      case Cx: compat_type; apply/esym.
        by rewrite compat_type_comm (compat_type_trans Cl)//(compat_type_trans _ C')// compat_type_comm.
      apply/contraFF/Cx => {}Cx.
      by rewrite (compat_type_trans C')//(compat_type_trans _ Cl)//.
    by case: ifP => // C''; rewrite compat_type_comm.
  case : a Tda {Ha} => //v'; rewrite deref_V fnd_set.
  case: eqP => //[->|vv]/=; first by congruence.
  by rewrite not_fnd//=compat_type_comm (compat_type_weak_eq Cl).
Qed. *)

Lemma tc_subst_deref prog s t e0 e1 e2 ty:
  tc_subst prog e0 s = Some e1 ->
  typechecks prog e1 t = Some (e2,ty) ->
  exists2 ty', typechecks prog e1 (deref s t) = Some (e2,ty') & 
    compat_type ty ty'.
Proof.
  move=> /eqP/chain_tc_subst Ch.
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
      by rewrite compat_type_comm -compat_type_weak.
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
    case: a Ta {Ha} => //v; rewrite typechecks_V (compat_type_weak_eq Cl) => +[<-<-].
    rewrite deref_V; case: (fndP s) => vs; last first.
      by rewrite [odflt _ _]/= typechecks_V => ->; eexists; rewrite//compat_type_comm.
    case: fndP => //vq _.
    have:= chainP Ch vs.
    rewrite/typechecks_add; case T: typechecks => [[ev tv]|]//=.
    case: fndP => //vv; last first.
      by move=> [?]; subst; exfalso; move: vq; rewrite !in_fsetU in_fset1 eqxx orbT.
    rewrite compat_type_weak.
    case: ifP => // C [?]; subst; exfalso.
    move: (coverE_chain Ch) vq => [z Hz /and4P[_ _ + _]].
    rewrite fsubUset => /andP[/fsubsetP/(_ _ vs)]; rewrite !in_fsetU.
    by move=> ->; rewrite orbT.
Qed.

(* Lemma tc_subst_deref_sigma prog v t e0 e1 (ve1 : v  \in domf e1) et tt s:
  tc_subst prog e0 s = Some e1 ->
  typechecks prog e1 t = Some (et, tt) ->
  mergeable_env e1 et ->
  compat_type e1.[ve1] tt ->
  tc_subst prog e1 (deref_sigma v t s) = Some (e1 + et).
Proof.
  rewrite/deref_sigma.
  elim_tc_subst prog e0 s e1 v t et tt ve1.
    move=> [?]; subst.
    set X := [fmap _ => _].
    have {X}-> : X = fmap0 by apply/fmapP => x; do 2 case: fndP => //.
    rewrite tc_subst1 => T M C; rewrite T/=.
    have /=[w? _] := coversE_typechecks T; subst.
    by rewrite fnd_cat ve1 in_fnd compat_type_weak compat_type_comm C catxzx.
  move=> Tx Tc M C.
  move: Tx; rewrite (tc_subst_in xs) (pick_smallestP Pk (isSomeP T)) valPE T A/=.
  move=> TS.
  have {IH} := IH _ _ _ _ _ _ TS Tc M C.
  have -> : [fmap x0 : domf s.[~x] => derefkv v t (s.[~ x] [` valP x0])] = [fmap x0 : domf s => derefkv v t (s [` valP x0])].[~x].
    clear; apply/fmapP => k; rewrite fnd_rem in_fset1.
    case: fndP => kf.
      have: k \in domf s.[~x] by [].
      rewrite {1}domf_rem in_fsetD in_fset1 => /andP[/negbTE /[dup] xk ->]ks.
      rewrite in_fnd ffunE valPE.
      suffices->: s.[~x][`kf] = s.[ks]; first by rewrite ffunE valPE.
      by apply/add_some; rewrite -!in_fnd fnd_rem// in_fset1 xk.
    have: k \notin domf s.[~x] by [].
    rewrite {1}domf_rem in_fsetD in_fset1.
    by case: eqP => //kx ks; rewrite not_fnd.
  case: (boolP (x == v)) => [/eqP?|/negbTE xv]; subst.
    by rewrite setf_rem1.
  set X := [fmap _ => _].
  have->: X.[~x].[v <- t] = X.[v <- t].[~x].
    apply/fmapP => w; rewrite !(fnd_set,fnd_rem) in_fset1.
    by case: eqP => //->; rewrite eq_sym xv.
  set G := X.[_ <- _].
  have xvt: x \in domf G by rewrite dom_setf in_fsetU xs orbT.
  have: tc_subst prog e1 fmap0.[x <- s.[xs]] = Some e1.
    have /=[w Hw _]:= coversE_typechecks T.
    have /=[y Hy D]:= add_var_subst_ext A.
    have [z Hz _] := coversE_tc_subst TS.
    rewrite tc_subst1 Hz -Hy catfA (typechecksP _ T).
    move: A; rewrite/add_var_subst fnd_cat.
    case: fndP => //xex; first by case: ifP => //.
    move=> [H]; rewrite fnd_cat.
    have: y = fmap0.[x <- weak tx].
      subst e'; move: H; rewrite notin_setC//.
      move=> H; apply/fmapP => k; move: H => /fmapP/(_ k).
      rewrite !fnd_cat !fnd_set (@not_fnd _ _ fmap0)//.
      case: fndP => kex.
        rewrite (not_fnd (fdisjointP_sym D _ kex)); case: eqP => //?.
        by subst k; rewrite kex in xex.
      by case: eqP => //.
    move=> ?; subst y.
    by rewrite fnd_set dom_setf in_fsetU in_fset1 eqxx/= compat_type_refl//.
  move=> H.
  have xe': x \in domf e'.
    move: A => /=; case: fndP => //xex.
      by case: ifP => //_[<-].
    by move=> [<-]; rewrite dom_setf in_fsetU in_fset1 eqxx.
  apply: tc_subst_rem.
    rewrite domf_cat.
    have /=[w Hw _]:= coversE_typechecks T.
    have [y Hy D]:= add_var_subst_ext A.
    have [z Hz _] := coversE_tc_subst TS.
    by rewrite Hz domf_cat !in_fsetU xe' orbT.
  rewrite tc_subst1 /G ffunE xv in_fnd ffunE valPE/=.

  have:= @tc_subst_derefkv prog e1 v t s.[xs] ve1 .
  (* rewrite T. *)

  (* apply: tc_subst_rem.
    subst; rewrite domf_cat.
    rewrite !domf_cat.

    have
    rew_par domf_cat. *)
Admitted. *)
