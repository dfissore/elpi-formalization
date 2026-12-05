From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import tree tree_prop ctx tree_vars tree_varsu unif fresh sig_lattice sig_compat valid_tree min_max_disj disj_tree typechecker1.
From elpi.apps Require Import derive derive.std.
From HB Require Import structures.

Module typechecks_matching.

Definition merge_env_ty (e1 e2: option (env * S)) :=
  match e1 with
  | None => None
  | Some (e1,t1) =>
    match e2 with
    | None => None
    | Some (e2,t2) =>
      if compat_type t1 t2 then merge_env (Some e1) (Some e2)
      else None
    end
  end.

Lemma merge_env_tyC: commutative merge_env_ty .
Proof.
  move=> x y.
  case: x => [[ex tx]|]; case: y => [[ey ty]|] //=.
  rewrite compat_type_comm mergeable_envC mer_catC//.
Qed.

Lemma merge_envC: commutative merge_env .
Proof.
  move=> x y.
  case: x => [ex|]; case: y => [ey|] //=.
  by rewrite mergeable_envC mer_catC.
Qed.

Definition merge_types1 prog :=
  foldl (fun e '(t1, t2) => 
    if e is Some e then
      match (typechecks prog e t2), (typechecks prog e t1) with
      | None, x | x, None => omap fst x
      | Some x, Some y => Some (if (fst y) == e then fst y else fst x)
      end
    else None
  ).

Definition merge_types_aux prog (e:env) t1 t2 :=
  let e1 := (typechecks prog e t2) in
  let e2 := (typechecks prog e t1) in
  let '(e1,e2,t) := if e1 == None then (e2,e1,t2) else (e1,e2,t1) in
  match e1 with
  | None => None
  | Some x =>
    if e2 == None then
      if is_var t then
        match t with Tm_V v => (merge_env_ty (Some (e.[v<-weak x.2],x.2)) e1) | _ => None end
      else None
    else
     (merge_env_ty e1 e2)
  end.

Lemma merge_types_aux_id prog e t:
  merge_types_aux prog e t t =
    omap fst (typechecks prog e t).
Proof.
  rewrite/merge_types_aux.
  by case: typechecks => [[??]|]//=; rewrite compat_type_refl mer_cat2 mergeable_env_refl.
Qed.

Definition merge_types prog :=
  foldl (fun e '(t1, t2) => 
    if e is Some e then
      merge_types_aux prog e t1 t2
    else None
  ).

Lemma merge_types_nil prog e:
  merge_types prog e [::] = e.
Proof. by []. Qed.

Lemma merge_types1_nil prog e:
  merge_types1 prog e [::] = e.
Proof. by []. Qed.

Lemma merge_types_none prog xs : merge_types prog (None) xs = None.
Proof. by elim: xs => //=[[t1 t2] xs IH]. Qed.

Lemma merge_types1_none prog xs : merge_types1 prog (None) xs = None.
Proof. by elim: xs => //=[[t1 t2] xs IH]. Qed.

Lemma merge_types1_consP prog e t1 t2 xs r:
  reflect
    (exists2 z, (
      ((typechecks prog e t2 = None /\ typechecks prog e t1 = Some z) \/
      (typechecks prog e t1 = None /\ typechecks prog e t2 = Some z)) \/
      exists x y, 
        [/\ typechecks prog e t2 = Some x, typechecks prog e t1 = Some y &
        z = (if (fst y) == e then y else x)]
      ) & (merge_types1 prog (Some z.1) xs = Some r))
    (merge_types1 prog (Some e) ((t1,t2) :: xs) == Some r)
  .
Proof.
  case: eqP => MT; constructor; move: MT => /=; do 2 case: typechecks => [[??]|]/=.
  - by move=> H; eexists; first (right; eexists _, _); rewrite//=fun_if.
  - by eexists; first (left; right).
  - by eexists; first (left; left).
  - by rewrite merge_types1_none.
  - move=> H1 [z [[[]// | []//] | [x[y[[?][?]?]]]] Ho]; apply: H1; subst; by rewrite fun_if in Ho.
  - by move=> H1 [z [[[]// | [_ [?]]] |[x[y[//]]]]] Ho; subst; auto.
  - by move=> H1 [z [[[_ [?]]// | []//] |[x[y[//]]]]] Ho; subst; auto.
  - move=> _ [x][[[]|[]]|[?[?[]]]]//.
Qed.

Lemma merge_types_cons prog e t1 t2 xs:
  merge_types prog (Some e) ((t1,t2) :: xs) = 
  merge_types prog ( merge_types_aux prog e t1 t2 ) xs.
Proof. by []. Qed.

(* Lemma merge_types_aux_ext prog e t1 t2 x:
  merge_types_aux prog e t1 t2 = Some x ->
  exists k, x = k + e.
Proof.
  rewrite/merge_types_aux.
  case T1: typechecks => [[e1 ty1]|]; case T2: typechecks => [[e2 ty2]|]//=.
    by (do 2 case: ifP => //) => M T [<-]; move: (coversE_typechecks T2) => /=[?->]; rewrite catfA; eexists.
    by case: t1 T2 => //=v; case: fndP => //ve _; (do 2 case: ifP => //) => M C[<-]; move: (coversE_typechecks T1) => /=[?->]; rewrite catfA; eexists.
  by case: t2 T1 => //=v; case: fndP => //ve _; (do 2 case: ifP => //) => M C[<-]; move: (coversE_typechecks T2) => /=[?->]; rewrite catfA; eexists.
Qed. *)

(* Lemma merge_types_ext prog e xs x:
  merge_types prog (Some e) xs = Some x ->
  exists k, x = k + e.
Proof.
  elim: xs x e => [|[t1 t2] xs IH]x e/=; first by move=> [<-]; exists fmap0; rewrite cat0f.
  case M : merge_types_aux => [e'|]; last by rewrite merge_types_none.
  by move: (merge_types_aux_ext M) => [w->]/IH[z->]; rewrite catfA; eauto.
Qed. *)

Lemma merge_types_consP prog e t1 t2 xs r:
  reflect
    (exists e1, exists2 z : env, 
      ([/\ typechecks prog e t2 = None, typechecks prog e t1 = Some e1 &
        exists v, [/\t2 = Tm_V v & 
          if v \in domf e1.1 then 
            (compat_type e1.2 (odflt e1.2 e1.1.[?v]) /\ z = e1.1)
          else (z = e1.1.[v<-weak e1.2])]]
       \/
      [/\typechecks prog e t1 = None, typechecks prog e t2 = Some e1 &
        exists v, [/\t1 = Tm_V v & 
        if v \in domf e1.1 then 
            (compat_type e1.2 (odflt e1.2 e1.1.[?v]) /\ z = e1.1)
          else (z = e1.1.[v<-weak e1.2])]])
      \/
      (exists e2,
        [/\ typechecks prog e t1 = Some e1, typechecks prog e t2 = Some e2,
        compat_type e2.2 e1.2, mergeable_env e2.1 e1.1 &
        mer_cat e2.1 e1.1 = z]
      ) & merge_types prog (Some z) xs = Some r)
    (merge_types prog (Some e) ((t1,t2) :: xs) == Some r)
  .
Proof.
  case: eqP => MT; constructor; move: MT => /=; rewrite/merge_types_aux.
  case T1: typechecks => [[ew tw]|]/=; case T2: typechecks => [[ex tx]|]/=.
  - (do 2 (case: ifP; last by rewrite merge_types_none)) => M C MT/=.
    by eexists _, _; first (right; eexists).
  - case: ifP; last by rewrite merge_types_none.
    case: t1 T2 => //=v; case: fndP => //=ve _ _; rewrite compat_type_refl.
    case: ifP; last by rewrite merge_types_none.
    move=> /mergeable_envP V M.
    have vv: v  \in domf e.[v <- weak tw].
      by rewrite dom_setf in_fsetU in_fset1 eqxx.
    have := V _ vv; rewrite ffunE eqxx => {}V.
    have {}V : forall x2 : v  \in domf ew, compat_type tw ew.[x2].
      by move=> x; have:= V x; rewrite compat_type_weak.
    case B: (v \in domf ew);
    (eexists _, _; first (left; right; split => //; eexists; split => //=; rewrite B//=)).
    - by rewrite in_fnd/=.
    - have <- //: mer_cat e.[v <- weak tw] ew = ew.
      move: (coversE_typechecks T1) B (V B) => [z/=-> W]/[dup].
      rewrite {1}domf_cat in_fsetU (negbTE ve) orbF => vz vze; rewrite getf_catl//.
      rewrite notin_setC// mer_cat_cat2 mer_cat_setL => C.
      by rewrite in_fnd min_comm min_weak_compat// setf_in.
    - have->//: ew.[v <- weak tw] = mer_cat e.[v <- weak tw] ew.
      move: (coversE_typechecks T1) B => [z/=-> W]; rewrite domf_cat in_fsetU (negbTE ve) orbF.
      move=> vz; rewrite (notin_setC _ ve) mer_cat_cat2 mer_cat_setL.
      by rewrite -catf_setr notin_setC// catfA -cat_set_eq not_fnd//vz.
  - case: ifP; last by rewrite merge_types_none.
    case: t2 T1 => //=v; case: fndP => //=ve _ _; rewrite compat_type_refl.
    case: ifP; last by rewrite merge_types_none.
    have vv: v  \in domf e.[v <- weak tx].
      by rewrite dom_setf in_fsetU in_fset1 eqxx.
    move=> /mergeable_envP V M; move: (V _ vv); rewrite ffunE eqxx => {}V.
    have {}V : forall x2 : v  \in domf ex, compat_type tx ex.[x2].
      by move=> x; have:= V x; rewrite compat_type_weak.
    case B: (v \in domf ex); 
    (eexists _, _; first (left; left; split => //; eexists; split => //=; rewrite B//=)).
    - by rewrite in_fnd//=.
    - have <- //: mer_cat e.[v <- weak tx] ex = ex.
      move: (coversE_typechecks T2) B (V B) => [z/=-> W]/[dup].
      rewrite {1}domf_cat in_fsetU (negbTE ve) orbF => vz vze; rewrite getf_catl//.
      rewrite notin_setC// mer_cat_cat2 mer_cat_setL => C.
      by rewrite in_fnd min_comm min_weak_compat// setf_in.
    - have->//: ex.[v <- weak tx] = mer_cat e.[v <- weak tx] ex.
      move: (coversE_typechecks T2) B => [z/=-> W]; rewrite domf_cat in_fsetU (negbTE ve) orbF.
      move=> vz; rewrite (notin_setC _ ve) mer_cat_cat2 mer_cat_setL.
      by rewrite -catf_setr notin_setC// catfA -cat_set_eq not_fnd//vz.
  - by rewrite merge_types_none.
  - move=> H1 [[e' ty][e2 Hx Hy]]; apply: H1.
    move: Hx => [[][T1 T2][v[T]]|[[ex tx][->-> C M /=?]]]/=; subst; last (by rewrite C M);
    rewrite T1 T2/= compat_type_refl; case: ifP => [ve' [+ ?]|ve' ?]; subst.
    - move: T1 => /=; case: fndP => //=ve _.
      move: (coversE_typechecks T2) => [x/=? _]; subst.
      rewrite domf_cat in_fsetU (negbTE ve) orbF in ve'.
      rewrite fnd_cat (negbTE ve) in_fnd/= => C.
      rewrite notin_setC//= mergeable_env_catLRid ifT; last first.
        rewrite mergeable_env_remL//mergeable_env_remR//mergeable_env_setL in_fnd.
        by rewrite compat_type_weak.
      by rewrite mer_cat_cat2 mer_cat_setL in_fnd min_comm min_weak_compat//setf_in.
    - move: T1 => /=; case: fndP => //ve _.
      move: (coversE_typechecks T2) => [x/=? _]; subst.
      rewrite domf_cat in_fsetU (negbTE ve) orbF in ve'.
      rewrite notin_setC//= mergeable_env_catLRid ifT; last first.
        by rewrite mergeable_env_remL//mergeable_env_remR//mergeable_env_setL not_fnd//ve'.
      by rewrite mer_cat_cat2 mer_cat_setL not_fnd?ve'//catf_setl (negbTE ve).
    - move: T1 => /=; case: fndP => //=ve _.
      move: (coversE_typechecks T2) => [x/=? _]; subst.
      rewrite domf_cat in_fsetU (negbTE ve) orbF in ve'.
      rewrite fnd_cat (negbTE ve) in_fnd/= => C.
      rewrite notin_setC//= mergeable_env_catLRid ifT; last first.
        by rewrite mergeable_env_remL//mergeable_env_remR//mergeable_env_setL in_fnd//= compat_type_weak.
      by rewrite mer_cat_cat2 mer_cat_setL in_fnd min_comm min_weak_compat//setf_in.
    - move: T1 => /=; case: fndP => //ve _.
      move: (coversE_typechecks T2) => [x/=? _]; subst.
      rewrite domf_cat in_fsetU (negbTE ve) orbF in ve'.
      rewrite notin_setC//= mergeable_env_catLRid ifT; last first.
        by rewrite mergeable_env_remL//mergeable_env_remR//mergeable_env_setL not_fnd//ve'.
      by rewrite mer_cat_cat2 mer_cat_setL not_fnd?ve'//catf_setl (negbTE ve).
Qed.

Lemma merge_types1_ext prog l e1 e2:
  merge_types1 prog (Some e1) l = Some e2 ->
  exists k, k + e1 = e2.
Proof.
  elim: l e1 e2 => //=[|[t1 t2] l IH] e1 e2.
    by move=> [->]; exists fmap0; rewrite cat0f.
  case T1: typechecks => //=[[e' s']|]; case T2: typechecks => //=[[ex sx]|]//=.
  - move: (coversE_typechecks T1) (coversE_typechecks T2).
    by move => /=[w->_][z->_]{}/IH[y<-]; case: ifP; rewrite catfA; eexists.
  - by move: (coversE_typechecks T1) => /=[w->_]{}/IH[y<-]; rewrite catfA; eexists.
  - by move: (coversE_typechecks T2) => /=[w->_]{}/IH[y<-]; rewrite catfA; eexists.
  - by rewrite merge_types1_none.
Qed.

Lemma merge_types1P prog l q e1 e2:
  merge_types1 prog (Some e1) l = Some e2 ->
  merge_types1 prog (Some (q+e2)) l = Some (q+e2).
Proof.
  elim: l q e1 e2 => [|[t1 t2] l IH] q e1 e2//=.
  case T1: typechecks => //=[[e' s']|]; case T2: typechecks => //[[ex sx]|]//=.
  - move=> /[dup]/merge_types1_ext[w<-{e2}]{}/IH.
    case: eqP => D; rewrite catfA; subst.
      by rewrite (typechecksP _ T2) /fst eqxx-catfA; case: typechecks => /=.
    rewrite (typechecksP _ T1)-catfA/fst.
    case T: typechecks => [[ex' ty']|]//; case: ifP => ///eqP Dx.
    by have /=[z? _] := coversE_typechecks T; subst => //.
  - move=> /[dup]/merge_types1_ext[w<-{e2}]{}/IH.
    rewrite catfA (typechecksP _ T1)/fst -catfA.
    case T: typechecks => [[ex' ty']|]//; case: ifP => ///eqP D.
    by have /=[z? _] := coversE_typechecks T; subst.
  - move=> /[dup]/merge_types1_ext[w<-{e2}]{}/IH.
    rewrite catfA (typechecksP _ T2)/fst -catfA.
    case T: typechecks => [[ex' ty']|]//.
      by rewrite ifT//.
    by rewrite/omap/obind/oapp//.
  - by rewrite merge_types1_none.
Qed.

Lemma merge_types1P' prog e1 e2 x:
  merge_types1 prog (Some e1) x = Some e2 ->
  merge_types1 prog (Some e2) x = Some e2.
Proof. by move=> /merge_types1P-/(_ fmap0); rewrite cat0f. Qed.

(* 
PROBLEMA DI UNIFICAZIONE/TIPI:

with g : (bool -> nat) -> T
with h : (str  -> nat) -> T
f : T -> T -> bool -> str -> nat -> nat

f (g X) (h Y) Z K (X Z) (Y K).
f   A     B   C D   E     E

in the end I have:
X : (bool -> nat)  Z : bool
Y : (str  -> nat)  K : str

and I unify: (X Z) = (Y K)
after unification, I get: Z = K, which have different types.
*)

Opaque merge_types.
Opaque merge_types1.

Lemma typechecks_appSid prog e ty f a:
  reflect (exists m ta l, 
    [/\typechecks prog e f = Some (e,arr m l ty), typechecks prog e a = Some (e,ta) &
      compat_type ta l])
    (typechecks prog e (Tm_App f a) == Some (e,ty)).
Proof.
  case: eqP => TS; constructor.
    move: TS => /=.
    rewrite/=; case Tf: typechecks => [[ef [|m tl tr]]|]//=.
    case Ta: typechecks => [[ea ta]|]//=.
      case: ifP => //=C[??]; subst.
      have?: ef = e; subst.
        move: (coversE_typechecks Ta) (coversE_typechecks Tf).
        by move => [x/=-> _][y-> _]; rewrite 2!catfA catxzx.
      by rewrite Ta; eexists _, _, _.
    case: a Ta => //=v + [??]; subst.
    rewrite in_fnd//=.
    have [w/=-> _] := coversE_typechecks Tf.
    by rewrite domf_cat dom_setf fsetUC -fsetUA in_fsetU in_fset1 eqxx.
  apply/contra_not/TS => {TS}-[m[ta[tl[Tf Ta C]]]]/=.
  by rewrite Tf Ta C.
Qed.

Lemma typechecks_appN prog e f a:
  reflect 
    (typechecks prog e f = None \/
      (exists e1 x, typechecks prog e f = Some (e1, b x)) \/
      exists e1 m l, exists2 ty, 
      typechecks prog e f = Some (e1,arr m l ty) &
        (typechecks prog e1 a = None /\ is_var a = false \/ 
        (exists ta e2, typechecks prog e1 a = Some (e2, ta) /\ compat_type ta l = false)))
    (typechecks prog e (Tm_App f a) == None).
Proof.
  case: eqP => TS; constructor; move: TS => /=.
    case Tf: typechecks => [[ef [|m tl tr]]|]//=; eauto.
    move=> H; right; right; eexists _, _, _, _ => //; move: H.
    case Ta: typechecks => [[ea ta]|]; last by destruct a => //; eauto.
    by case: ifP => //C _; right; eexists _, _ => //.
  apply/contra_not => -[->//|[[x[y->//]]|[?[?[?[?->[[-> V]|[?[?[->->//]]]]]]]]]].
  by destruct a.
Qed.

Lemma rigid_head_deref_list v t l:
  all (fun '(x, y) =>
    if (~~ flex_head x) ∧ (~~ flex_head y) then get_tm_hd x == get_tm_hd y
    else true) (deref_list v t l) ->
  all (fun '(x, y) =>
    if (~~ flex_head x) ∧ (~~ flex_head y) then get_tm_hd x == get_tm_hd y
    else true) l.
Proof.
  elim: l => [|[t1 t2] xs IH]//=/andP[H1 {}/IH->]; rewrite andbT.
  move: H1; rewrite !flex_head_deref/flex_head.
  case g1: get_tm_hd => //[p]; case g2: get_tm_hd => //=[p'].
  by rewrite (callabe_some_deref _ g1) (callabe_some_deref _ g2).
Qed.

Lemma montanari_rigid_heads pf froz s l:
  idempotent s -> disjoint_L s l ->
  montanari pf froz s l ->
  all (fun '(x,y) => 
    if ~~flex_head x && ~~flex_head y 
    then get_tm_hd x == get_tm_hd y else true) l.
Proof.
  montanari_ind pf froz s l => //= I + /IH/={}IH.
  - rewrite disjoint_L_cons => /and3P[_ Dt Dl].
    by rewrite IH// eqxx if_same.
  - rewrite !disjoint_L_cons/= !fdisjointXU -!andbA => /and5P[D1 D2 D3 D4 D5].
    have D: disjoint_L s [:: (f1, f2),  (a1, a2)  & l] .
      by rewrite !disjoint_L_cons/= D1 D2 D3 D4.
    by have {IH I D}:= IH I D => /=/and3P[-> _ ->].
  - rewrite disjoint_L_cons/= => /and3P[D1 D2 Dl].
    have vv: v'  \notin vars (Tm_V v) by rewrite in_fset1 eq_sym.
    apply/rigid_head_deref_list/IH/disjoint_L_set => //.
    by apply/idempotent_deref_sigma.
  - rewrite disjoint_L_cons/= => /and3P[D1 D2 Dl].
    apply/rigid_head_deref_list/IH/disjoint_L_set => //.
    by apply/idempotent_deref_sigma.
  - rewrite disjoint_L_cons/= => /and3P[D1 D2 Dl].
    by rewrite andbF/=IH//disjoint_L_cons D1 D2.
Qed.

Fixpoint arg_nb t := match t with Tm_App t _ => (arg_nb t).+1 | _ => 0 end.

Lemma flex_head_app f a: flex_head (Tm_App f a) = flex_head f.
Proof. by []. Qed.

Lemma arg_nb_deref s t:
  ~~ flex_head t -> arg_nb (deref s t) = arg_nb t.
Proof. by elim: t => //=[f Hf a _]/Hf->. Qed.

Lemma arg_nb_deref_list v t l:
  all (fun '(x, y) =>
    if ~~flex_head x && ~~flex_head y then
    arg_nb x == arg_nb y else true) (deref_list v t l) ->
  all (fun '(x, y) => 
    if ~~flex_head x && ~~flex_head y then 
    arg_nb x == arg_nb y else true) l.
Proof.
  elim: l => [|[t1 t2] xs IH]//=/andP[H1 {}/IH->]; rewrite andbT.
  move: H1; rewrite !flex_head_deref/flex_head.
  case g1: get_tm_hd => //=[p]; case g2: get_tm_hd => //=[p'].
  by rewrite !arg_nb_deref///flex_head (g1, g2).
Qed.

Lemma montanari_arg_nb pf froz s l:
  idempotent s -> disjoint_L s l ->
  montanari pf froz s l ->
  all (fun '(x,y) => 
    if ~~flex_head x && ~~flex_head y then arg_nb x == arg_nb y
    else true) l.
Proof.
  montanari_ind pf froz s l => //= I + /IH/={}IH.
  - by rewrite disjoint_L_cons => /and3P[_ Dt Dl]; rewrite eqxx IH// if_same.
  - rewrite !disjoint_L_cons/= !fdisjointXU -!andbA !flex_head_app => /and5P[D1 D2 D3 D4 D5] .
    have D: disjoint_L s [:: (f1, f2),  (a1, a2)  & l] .
      by rewrite !disjoint_L_cons/= D1 D2 D3 D4.
    by have /and3P[-> _ ->] := IH I D.
  - rewrite disjoint_L_cons/= => /and3P[D1 D2 Dl].
    have vv: v'  \notin vars (Tm_V v) by rewrite in_fset1 eq_sym.
    apply/arg_nb_deref_list/IH/disjoint_L_set => //.
    by apply/idempotent_deref_sigma.
  - rewrite disjoint_L_cons/= => /and3P[D1 D2 Dl].
    apply/arg_nb_deref_list/IH/disjoint_L_set => //.
    by apply/idempotent_deref_sigma.
  - rewrite disjoint_L_cons/= => /and3P[D1 D2 Dl].
    by rewrite andbF/=IH//disjoint_L_cons D1 D2.
Qed.

Lemma same_type_arg_nb_tm_hd prog e e1 e2 t1 t2:
  get_tm_hd t1 = get_tm_hd t2 ->
  arg_nb t1 = arg_nb t2 ->
  typechecks prog e t1 = Some e1 ->
  typechecks prog e t2 = Some e2 ->
  e1.2 = e2.2.
Proof.
  elim: t1 t2 e e1 e2 => /=[p|v|f Hf a _][p'|v'|f' a']//= e e1 e2.
  - by move=> [-> _]->[->].
  - by move=> [-> _]->[->].
  move=> hd[ag].
  case Tf: typechecks => [[ex [|m1 l1 r1]]|]//.
  case Tf': (typechecks _ _ f') => [[ey [|m2 l2 r2]]|]//.
  have {hd ag Hf Tf Tf'}[???] := Hf _ _ _ _ hd ag Tf Tf'; subst; clear.
  case: typechecks => [[ew tw]|].
    case: ifP => //C[<-{e1}]/=.
    case: typechecks => [[ez tz]|].
      by case: ifP => //C'[<-{e2}]//=.
    by case: a' => //=v [<-].
  case: a => //v[<-].
  case: typechecks => [[ez tz]|].
    by case: ifP => //_ [<-].
  by case: a' => //?[<-].
Qed.

Fixpoint var_sub_tm_eq t1 t2 :=
  match t1, t2 with
  | Tm_App f1 a1, Tm_App f2 a2 =>
    var_sub_tm_eq f1 f2 `|` var_sub_tm_eq a1 a2
  | Tm_P _, _ | _, Tm_P _ => fset0
  | Tm_V x, Tm_V y => if x == y then [fset x] else fset0
  | _, _ => fset0
  end.

Lemma var_sub_tm_eq_refl t: var_sub_tm_eq t t = vars t.
Proof. by elim: t => //=[v|f -> a ->]//; rewrite eqxx. Qed.

Lemma typechecks_montanari froz prog e0 e1 e3 s1 s2 l:
  idempotent s1 -> disjoint_L s1 l ->
  montanari true froz s1 l = Some s2 ->
  tc_subst prog e0 s1 = Some e1 ->
  all (fun '(t1,t2) => var_sub_tm_eq t1 t2 `<=` codom_vars s1) l ->
  merge_types prog (Some e1) l = Some e3 ->
  tc_subst prog e0 s2 = Some e3.
Proof.
  move: e0 e1 e3 s2.
  montanari_ind true froz s1 l => e0 e1 e3 s2// I.
  - by move=> _ [<-] T _ [<-]; rewrite merge_types_nil.
  - rewrite disjoint_L_cons/= var_sub_tm_eq_refl => /and3P[H _ D] MO T/=.
    have {}IH := IH _ _ _ _ I D MO.
    move=> /andP[S X].
    move=> /eqP/merge_types_consP[[ex tx][z[[][]->//|]]]/=.
    move=> [[ez tz][/[dup]Tx->[??] _ _ ?]]; subst; rewrite/=mer_cat2 => M.
    suffices ? : ez = e1; subst; first by apply: IH M.
    have /=[z? /and4P[Hz1 _ Hz2 _]] := coversE_typechecks Tx; subst.
    apply/fmapP => key; rewrite fnd_cat; case: fndP => ke1//.
    have Ht: vars t `<=` domf e1.
      have [w?/and4P[Hw1 _ Hw2 _]] := coversE_tc_subst T.
      by apply/fsubset_trans/Hw2; rewrite fsubsetU//S orbT.
    have:= fsubset_trans Hz1 Ht.
    by move=> /fsubsetP-/(_ key); rewrite (negbTE ke1); case: fndP => //?/(_ isT).
  - { rewrite !disjoint_L_cons /fst/snd ![vars (Tm_App _ _)]/= !fdisjointXU -!andbA => /and5P[sf1 sa1 sf2 sa2 D] M.
    rewrite/= fsubUset => H1 /andP[/andP[Hf Ha] Hy].
    have D': disjoint_L s1 [:: (f1, f2),  (a1, a2)  & l].
      by rewrite !disjoint_L_cons/=sf1 sf2 sa1 sa2.
    have {}Hy: all (fun '(t1, t2) => var_sub_tm_eq t1 t2 `<=` codom_vars s1)
      [:: (f1, f2),  (a1, a2)  & l] by rewrite/=Hf Ha.
    move/norP: Hrigid => [R1 R2]/=.
    have {Hy}IH := IH _ _ _ _ I D' M _ Hy.
    have HD: get_tm_hd f1 = get_tm_hd f2.
      have:= montanari_rigid_heads I D' (isSomeP M).
      by move=> /= /andP[]; rewrite R1 R2 => /eqP.
    have AG: arg_nb f1 = arg_nb f2.
      have:= montanari_arg_nb I D' (isSomeP M).
      by move=> /andP[]; rewrite R1 R2 => /eqP.
    move=> /eqP/merge_types_consP[[ex ek][z M1]] M2.
    apply: IH H1 _.
    apply/eqP/merge_types_consP.
    move: M1=> [].
      by move=> [][] _ _ [?[]]//.
    move=> [[ey ty][T1 T2/= C Mx ?]]; subst.
    move: T1 T2 => /=.
    case Tf1: typechecks => [[ef1 [|m tl tr]]|]//=.
    case Tf2: (typechecks _ e1) => [[ef2 [|m' tl' tr']]|]//=.
    move: (same_type_arg_nb_tm_hd HD AG Tf1 Tf2) => [???]; subst => /=.
    move=> H1 H2.
    do 2 eexists.
      right; eexists; split => //=; first by destruct m'; rewrite compat_type_refl/=.
      move: H1 H2.
      case Ta1: typechecks => [[ea1 ta1]|]/=; case Ta2: typechecks => [[ea2 ta2]|]/=.
      - (do 2 case: ifP) => //Ca1 Ca2 [??][??]; subst.
        move: (coversE_typechecks Ta1) (coversE_typechecks Ta2).
        by move=> /=[x? _][y? _]; subst; move: Mx; rewrite mergeable_env_catLR => /and4P[].
      - case: ifP => //; case: a2 {Hneq sa2 M D' Ha} Ta2 => //=v.
        case: fndP => //vef2 _ C' [??][??]; subst.
        move: (coversE_typechecks Ta1) => /=[x? _]; subst; move: Mx.
        by rewrite notin_setC// mergeable_env_catLR => /and4P[].
      - case: ifP => //; case: a1 {Hneq sa1 M D' Ha} Ta1 => //=v.
        case: fndP => //vef2 _ C' [??][??]; subst.
        move: (coversE_typechecks Ta2) => /=[x? _]; subst; move: Mx.
        by rewrite notin_setC// mergeable_env_catLR => /and4P[].
      - case: a1 {Hneq sa1 M D' Ha} Ta1 => //v1.
        case: a2 {sa2} Ta2 => //=v2; do 2 case: fndP => //.
        move=> vf1 vf2 _ _ [??][??]; subst.
        by move: Mx; rewrite notin_setC//(notin_setC _ vf1) mergeable_env_catLR => /and4P[].
    apply/eqP/merge_types_consP.
    (* have M21: mergeable_env ef2 ef1.
      move: (coversE_typechecksV H1) (coversE_typechecksV H2) Mx.
      by move=> /=[w -> _][z -> _]; rewrite mergeable_env_catLR => /and4P[]. *)
    have m2x: mergeable_env ef2 ex.
      move: (coversE_typechecksV H1) (coversE_typechecksV H2) Mx.
      by move=> /=[w -> _][z -> _]; rewrite mergeable_env_catLR mergeable_env_catR => /and4P[_ ->]//.
    have m1y: mergeable_env ef1 ey.
      rewrite mergeable_envC.
      move: (coversE_typechecksV H1) (coversE_typechecksV H2) Mx.
      by move=> /=[w -> _][z -> _]; rewrite mergeable_env_catLR mergeable_env_catL => /and4P[_ _ ->]//.
    case Ta1: typechecks H1 => [[ea1 ta1]|]; case Ta2: typechecks H2 => [[ea2 ta2]|];
    repeat case: ifP => //.
    - move=> C1 C2[??][??]; subst.
      have [ty1-> Ca1] := typechecksPx m2x Ta1.
      have := typechecksPx m1y Ta2; rewrite mer_catC => -[ty2->Ca2].
      eexists _, _.
        right; eexists; split => //=.

Admitted.

Lemma var_sub_tm_eq_sub t1 t2:
  var_sub_tm_eq t1 t2 `<=` vars t1 `&` vars t2.
Proof.
  elim: t1 t2 => [p|v|f Hf a Ha][p'|v'|f' a']//=.
    by case: eqP => //->; rewrite fsetIid.
  rewrite !fsubUset !(fsubset_trans (Hf _)) ?(fsubset_trans (Ha _))//;
  by rewrite !fsubsetI !fsubIset//(fsubsetUr,fsubsetUl)//orbT.
Qed.

Lemma typechecks_matching prog froz s0 s1 q h ef g e2t e2h ta ta':
  idempotent s0 ->
  vars q # vars h ->
  matching true froz h q s0 = Some s1 ->
  tc_subst prog ef s0 = Some g ->
  typechecks prog g q = Some (e2t, ta) ->
  typechecks prog g h = Some (e2h, ta') ->
  mergeable_env e2t e2h ->
  compat_type ta ta' ->
  tc_subst prog ef s1 = Some (e2h + e2t).
Proof.
  move=> I V + Ts Tq Th Mg C; rewrite/matching => M.
  have {M}/= := typechecks_montanari I (disjoint_L_deref _ _ I) M Ts.
  have->: (var_sub_tm_eq (deref s0 h) (deref s0 q) `<=` codom_vars s0).
    apply: (fsubset_trans (var_sub_tm_eq_sub _ _)).
    move : (vars_tm_deref_sub s0 h) (vars_tm_deref_sub s0 q) => Sh Sq.
    suffices H: vars (deref s0 h) `&` vars (deref s0 q) `<=` (codom_vars s0 `|` vars h) `&` (codom_vars s0 `|` vars q).
      by apply/(fsubset_trans H); rewrite -fsetUIr fsubUset fsubset_refl/= disjoint_fsetI0// fdisjoint_sym.
    by apply/fsetISS/vars_tm_deref_sub.
  move=> /(_ _ isT) H.
  have [th Th' Ch]: exists2 th, typechecks prog g (deref s0 h) = Some (e2h,th) & compat_type ta' th.
    by have [x-> C'] := tc_subst_deref Ts Th; eexists.
  have [tq Tq' Cq]: exists2 tq, typechecks prog g (deref s0 q) = Some (e2t,tq) & compat_type ta tq.
    by have [x-> C'] := tc_subst_deref Ts Tq; eexists.
  have {}C: compat_type tq th.
    by rewrite compat_type_comm (compat_type_trans _ Cq)// compat_type_comm (compat_type_trans C)//.
  have: merge_types prog (Some g) [:: (deref s0 h, deref s0 q)] = Some (e2h+e2t).
    apply/eqP/merge_types_consP; rewrite Th' Tq'/=; eexists _, _.
      right; do 2 eexists => //=.
    rewrite merge_types_nil/=.
    have [x/=?/and3P[_ w _]]:= coversE_typechecks Th'; subst.
    have [y/=?/and3P[_ k _]]:= coversE_typechecks Tq'; subst.
    rewrite mer_cat_cat2 -catfA catxzx mer_catC catfA.
    f_equal; apply/fmapP => key.
    rewrite 3!fnd_cat; case: fndP => //kg.
    rewrite mer_catE; case: fndP => //kx; case: fndP => ky//.
    have:= forallP w [`kx]; rewrite valPE => /eqP->.
    have:= forallP k [`ky]; rewrite valPE => /eqP->.
    rewrite min_comm min_weak_compat//= compat_type_weak.
    have k1: key \in domf (y+g) by rewrite domf_cat in_fsetU ky.
    have k2: key \in domf (x+g) by rewrite domf_cat in_fsetU kx.
    move/mergeable_envP: Mg => /(_ key k1 k2).
    by rewrite !getf_catl//compat_type_comm.
  by move=> /H.
Qed.

End typechecks_matching.

Lemma typecheck_query_head prog froz t h s1 ty s0 xt e1t e2t tt e1h e2h th:
  idempotent s0 ->
  vars t # vars h -> vars_sigma s0 # vars h -> 
  vars t # domf e1h -> vars_sigma s0 # domf e1h -> 
  vars t # domf s0 -> domf xt # domf e1h -> domf e1t # vars h ->
  domf e1t # domf e1h ->
  tc_subst prog xt s0 = Some e1t -> 
  typechecks prog e1t t = Some (e2t, tt) ->
  typechecks prog e1h h = Some (e2h, th) ->
  query_head u prog froz t h s0 = Some (ty, s1) ->
  [/\ (tc_subst prog (e2t + e1h) s1 = Some (e2t + e2h)), (tt = ty) & (th = tt)].
Proof.
  elim: t h s1 ty s0 xt e1t e2t tt e1h e2h th =>
    [p [p'|//|//]|v//|f Hf a Ha h] s1 ty s0 xt e1t e2t tt e1h e2h th/= I.
  - case:eqP => //<-; case: fndP => //pP _ _ _ _ _ D _ Dx T[??][??][??]; subst.
    (* by rewrite disjoint_catfC//(tc_substP _ T). *)
    admit.
  - case: h => //f' a' {Ha}.
    rewrite 3!fdisjointUX/=4!fdisjointXU -!andbA.
    move => /and4P[ff fa af aa] /andP[s0f s0a] /andP[f1h a1h] s01.
    move=> /andP[fs0 as0] xth /andP[e1f' e1a'] M Ts0.
    case Tf: typechecks => [[ef [|mf tlf trf]]|]//.
    case Tf': (typechecks _ _ f') => [[ef' [|mf' tlf' trf']]|]//.
    case Q: query_head => //=[[[|mx tfx trx] s0']]//=.
    case IF: (_ a' a) => //=[s0''] ++ [??]; subst.
    have [{}Hf [???][???]] := Hf _ _ _ _ _ _ _ _ _ _ _ I ff s0f f1h s01 fs0 xth e1f' M Ts0 Tf Tf' Q; subst.
    have/= I':= idempotent_query_head I Q.
    have {}IF : matching true (if mx == input then froz else fset0) a' a s0' = Some s1 by case: eqP IF.
    have /=[w Hw /and4P[H1w _ _ H4w]] := coversE_typechecks Tf.
    have /=[z Hz /and4P[H1z _ _ H4z]] := coversE_typechecks Tf'.
    have Mff: domf ef # domf ef'.
      subst.
      rewrite !domf_cat fdisjointXU 2!fdisjointUX M.
      rewrite (fdisjointWl H1w (fdisjointWr H1z ff)).
      by rewrite (fdisjointWr H1z)//(fdisjointWl H1w).
    move=> Ta Ta'.
    have Dx:  domf e2t # domf e1h.
      have /=[x Hx /and4P[H1x _ _ H4x]] := coversE_typechecksV Ta; subst.
      by rewrite !domf_cat !fdisjointUX M (fdisjointWl H1x a1h) (fdisjointWl H1w)//.
    have Dy: domf ef' # domf e2t.
      rewrite Hz domf_cat fdisjointUX (fdisjoint_sym (domf e1h)) Dx andbT.
      have /=[x Hx /and4P[H1x _ _ H4x]] := coversE_typechecksV Ta.
      subst; rewrite !domf_cat !fdisjointXU.
      rewrite fdisjoint_sym (fdisjointWr H1z (fdisjointWl H1x _))//.
      rewrite fdisjoint_sym (fdisjointWr H1z (fdisjointWl H1w _))//.
      by rewrite (fdisjointWl H1z)//fdisjoint_sym.
    have Dz: domf ef' # vars a.
      by subst; rewrite domf_cat fdisjointUX fdisjoint_sym (fdisjointWr H1z)// (fdisjoint_sym)//.
    have Dw: domf ef # vars a'.
      by subst; rewrite domf_cat fdisjointUX fdisjoint_sym (fdisjointWr H1w)// (fdisjoint_sym)//.
    have Dk: domf e2t # domf e2h.
      move: (coversE_typechecksV Ta') (coversE_typechecksV Ta) => /=[x Hx /and4P[H1x _ _ H4x]][k Hk /and4P[H1k _ _ H4k]].
      rewrite Hx Hk !domf_cat !fdisjointUX !fdisjointXU Mff.
      by rewrite !(fdisjointWl H1k)//=?(fdisjointWr H1x)//fdisjoint_sym.
    case Ta: typechecks Ta => [[ea ta]|]//; case Ta': typechecks Ta' => [[ea' ta']|]//=.
    - do 2 case: ifP => //.
      move=> C1 C2[??][??]; subst th tt ea ea'; split => //.
      have := typechecks_matching.typechecks_matching I' aa IF Hf.
      rewrite compat_type_comm in C2.
      rewrite (typechecks_disjL Dw Ta')/= (disjoint_catfC Mff) (typechecks_disjL Dz Ta)/=.
      move=> /(_ _ _ _ _ erefl erefl).
      rewrite mergeable_env_catLR (compat_type_trans C1 C2) (mergeable_disj Dk).
      rewrite !mergeable_env_remL ?mergeable_env_remR//=; last first.
        by rewrite mergeable_disj//fdisjoint_sym.
        by rewrite (typechecks_mergeable Ta').
        by rewrite mergeable_envC (typechecks_mergeable Ta).
      move/(_ isT isT).
      move: (coversE_typechecks Ta') (coversE_typechecks Ta) => /=[x Hx /and4P[H1x _ _ H4x]][k Hk /and4P[H1k _ _ H4k]].
      have->: ef + e2h + (ef' + e2t) = e2t + e2h.
        rewrite Hk !catfA -3!(catfA ef) catxzx Hx -(catfA x) catf2.
        have H1: domf ef' # domf (k + ef).
          by rewrite domf_cat fdisjointXU (fdisjointWr H1k)//fdisjoint_sym.
        have H2: domf (k + ef) # domf x.
          by rewrite domf_cat fdisjointUX !(fdisjointWr H1x)//(fdisjointWl H1k)//.
        by rewrite catfA (disjoint_catfC H2) catfA -2!catfA (disjoint_catfC H1) !catfA.      
      admit.
    - case: ifP => //Ca + [??]; subst ea ty.
      case: a' IF fa aa s0a e1a' Ta' Dw => //v IF.
      rewrite typechecks_V !fdisjointX1; case: fndP => //.
      move=> vef' vf va vs0 ve1t _ vef [??]; subst tt e2h; split => //.
      have: v \notin vars f'.
        have /=[x Hx /and4P[H1x _ H2x _]] := coversE_typechecks Tf'.
        by apply/contra/vef'/fsubsetP.
      move=> vf'.
      have vs0': v \notin vars_sigma s0'.
        have /=-> := query_head_limits I ff Q.
        by rewrite 2!in_fsetU (negbTE vs0) (negbTE vf) (negbTE vf').
      have vds0': v \notin domf s0' by move: vs0'; rewrite in_fsetU => /norP[].
      move: IF; rewrite matching_Vd//.
      case: ifP => vfroz.
        case: a af a1h as0 Dz Ta va => //=v'.
        rewrite !fdisjoint1X !fdisjointX1 in_fset1/=.
        case: fndP => //=v'ef v'f' v1h' v's0 v'ef' [??] EQ; subst e2t ta.
        case: fndP => //=v's0'.
          case X: s0'.[v's0'] => //[vx]; case: ifP => // H [?]; subst s1.
          admit.
        case: ifP => // H[?]; subst s1.
        admit.
      move=> [?]; subst s1.
      admit.
    - admit.
    - case: a af a1h as0 Dz Ta aa IF => //v.
      rewrite !fdisjoint1X fdisjointX1/=; case: fndP => //.
      move=> vef vf' ve1h vs0 vef' _ va'.
      case: a' fa s0a e1a' Dw Ta' va' => // v'.
      rewrite !fdisjointX1/= in_fset1; case: fndP => //v'ef' v'f v's0 v'e1t v'ef _ vv.
      move=> +[??][??]; subst th tt e2h e2t => IF.
      have: v' \notin vars f'.
        have /=[x Hx /and4P[H1x _ H2x _]] := coversE_typechecks Tf'.
        by apply/contra/v'ef'/fsubsetP.
      move=> v'f'.
      have vs0': v' \notin vars_sigma s0'.
        have /=-> := query_head_limits I ff Q.
        by rewrite 2!in_fsetU (negbTE v's0) (negbTE v'f) (negbTE v'f').
      move: IF; rewrite matching_Vd//; last by rewrite in_fset1 eq_sym.
      case: ifP => v'froz//; last first.
        move=> [?]; subst; split => //.
        admit.
      case d: deref => //[vx].
      case: ifP => //vxfroz[?]; subst s1.
      admit.
Admitted.

(*Lemma typecheck_select rs t p k s n ign e0 e1 e2 e3 ty:
  fresh (vars_atoms k) <= n -> fresh (vars_sigma s) <= n ->
  fresh (vars t) <= n -> fresh (domf e0) <= n ->
  vars t # domf s ->
  typechecks_rules p rs ->
  all_min n (v_prog rs) ->
  tc_subst p e0 s = Some e1 ->
  typechecks p e1 t = Some (e2, ty) ->
  typechecks_atoms p e2 k = Some e3 ->
  exists2 ex : env,
  typechecks_tree p ign e2
    match select u p t rs s with
    | [::] => KO
    | (s0, r) :: xs => Or None s0 (big_or r xs)
    end k = Some (ex + e3) & 
     min_maxS (domf ex) n (maxn n
      (max_set
      (vars_selected (select u p t rs s))).+1).
Proof.
  move=> kn sn tn en vst ++ ts tt tk.
  elim: rs ign => [|[h b] rs IH] ign//=.
    have [w ? _] := coversE_tc_atoms tk; subst.
    eexists => //.
      rewrite catfA.
    by rewrite mergeable_env_catL mergeable_env_remLA/=.

    (* move=> _ _.
    move: ts tt tk.
    move=>/coversE_tc_subst[w ->{e1} Hw]/coversE_typechecks[/= z->{e2} Hz]/coversE_tc_atoms[y->{e3}Hy].
    eexists; rewrite//!catfA restrictf_cat restrictfT sub_cat; last by rewrite domf_restrict fsubsetIl.
    by exists fmap0; rewrite//cat0f. *)
  rewrite v_prog_cons !all_minU -andbA => /andP[tr trs]/= /and3P[mh mb mrs].
  case Q: query_head => [[ty' s']|]/=; last by apply: IH.
  have {IH}[ex T M] := IH s' trs mrs.
  rewrite/= tc_tree_big_or tc_tree_big_and/=.
  move: tr; rewrite/typechecks_rule/=.
  case th: typechecks => [[eh [[|pr]|]]|]//=.
  case tb: typechecks_atoms => [ea|]// _.
  have:= typecheck_query_head _ _ _ _ _ _ _ _ ts tt th Q.
  rewrite !fdisjointX0 mergeable_envx0 => -[]//.
    admit.
    by apply: min_max_SD tn _.
    by apply: min_max_SD sn _.
  rewrite catf0 => {}ts M' ??; subst.
  rewrite ts; rewrite typecheck_atoms_cat.
  have Db: domf e2 # vars_atoms b.
    admit.
  have Dk: domf ea # vars_atoms k.
    admit.
  rewrite (typechecks_atoms_disj Db tb)/=T/=.
  rewrite mer_catC.
    rewrite (typechecks_atoms_disj _ tk)//= mergeable_env_catL M andbT ifT.
      eexists => //.
      by rewrite -catfA (mer_catC M) catfA mergeable_env_catR mergeable_env_remRA//=. *)
    
(*     

    have:= (typechecks_atomsP ea tk).

  have d2b: domf e2 # vars_atoms b.
    have /=[a? /and4P[Ha _ Hb Hc]]:= coversE_tc_subst ts; subst.
    have /=[x? /and4P[Hd _ He Hf]]:= coversE_typechecks tt; subst.
    rewrite !domf_cat !fdisjointUX; apply/and3P; split.
      by apply/fdisjointWl/min_max_SD/mb/tn.
      by apply/fdisjointWl/min_max_SD/mb/sn.
    by apply/min_max_SD/mb.
  rewrite mer_catC// in ts'.

  suffices -> : tc_subst p e3 s' = Some e3.
    rewrite typecheck_atoms_cat.
    suffices -> : typechecks_atoms p e3 b = Some e3.
      rewrite/= -(cat0f e3)//(typechecks_atomsP _ tk) cat0f.
      have [?<-] := tc_tree_ext T; rewrite /=mergeable_env_catR.
      by rewrite mergeable_env_remRA//mergeable_env_refl//.
    admit.
  admit. *)
(*  have d2a: domf e2 # domf ea.
    admit.
  have dak: domf ea # vars_atoms k.
    admit.
  rewrite ts' typecheck_atoms_cat (typechecks_atoms_disj _ tb)//=.
  rewrite disjoint_catfC// (typechecks_atoms_disj _ tk)//=.
  have m3z: mergeable_env e3 z.
    admit.
  have maz: mergeable_env ea z.
    admit.
  have ma3w: mergeable_env (ea + e3) w.
    rewrite Hz mergeable_env_catLR !mergeable_env_IR//=.
      by rewrite mergeable_env_remLA.
    by rewrite mergeable_env_remL.
  rewrite ma3w/=; eexists => //.
  rewrite {1}Hz (@mer_catC z e3.[& _]); last first.
    by rewrite mergeable_env_IR// mergeable_envC.
  rewrite -catfA (catfA e3) catxxI (mer_catC m3z) catfA.
  rewrite fsetIsub; last by rewrite !domf_cat fsetUC fsetUA fsubsetUr.
  eexists => //.
  rewrite domf_cat min_maxU vars_selected_cons/=.
  set W := vars_selected _ in Mz *.
  set Z := maxn _ _ in Mz.
  set X := maxn _ _.
  have zx: Z <= X.
    rewrite /X max_setUU.
    rewrite-!maxnSS !leq_max !geq_max !leqnn/= andbT.
    by case : leqP => ///leqW->; rewrite orbT.
  rewrite (min_max_leqr zx Mz)//=andbT.
  have /=[x? /and4P[xh _ hx _]] := coversE_typechecks th; subst.
  have /=[y? /and4P[yb _ byy _]] := coversE_tc_atoms tb; subst.
  rewrite catf0 in hx, byy *.
  rewrite domf_cat min_maxU.
Admitted. *)

Axiom ren_sig : {fmap V -> V} -> env -> env.
Axiom ren_sig0: forall x, ren_sig x fmap0 = fmap0.

Lemma typechecks_ren s t m e1 e2 ty:
  typechecks s e1 t = Some (e2, ty) ->
  typechecks s (ren_sig m e1) (ren m t) = Some (ren_sig m e2, ty).
Proof.
  elim: t e1 e2 ty => //=[p|v|f Hf a Ha] e1 e2 ty.
  - case: fndP => //=ps[<-<-]; eexists => //.
  - case: fndP => //=ve1[<-<-]/=.
    (* case: fndP => //=. *)
    admit.
  - case Tf: typechecks => //[[ef [|mode tl tr]]]//=.
    rewrite (Hf _ _ _ Tf).
    case Ta: typechecks => //[[ea ta]|].
      by case: ifP => //=cal[<-<-{e2 ty}]; rewrite (Ha _ _ _ Ta) cal.
    case: a {Ha} Ta => //=v.
    case: fndP => //=vef _[<-<-].
Admitted.

Lemma typechecks_atom_ren q n m s e0 e1 b:
  domf q = vars_atom b ->
  typechecks_atom s e0 b = Some e1 ->
  typechecks_atom s (ren_sig m e0) (fresh_atom n (q+m) b).2 = Some (ren_sig (fresh_atom n (q+m) b).1.2 e1).
Proof.
  case: b => //=[|t].
    by move=> /fmap_nil->[<-]; rewrite cat0f.
  move=> qt.
  case T: typechecks => //[[ex [[|ty]|]]]//= [<-{e1}].
  rewrite !push/=.
  have:= (typechecks_ren _ T).
  admit.
Admitted.

Lemma typechecks_atoms_ren q n m s e0 b:
  typechecks_atoms s e0 b ->
  typechecks_atoms s (ren_sig m e0)
    (fresh_atoms n (q+m) b).2.
Proof.
  elim: b e0 n m => [|x xs IH] e0 n m//=.
  rewrite !push/=.
  set Y := fresh_atom _ _ _.
  set X := fresh_atoms _ _ _.
  case T: typechecks_atom => //=[ex] H.
  have {}IH:= IH _ _ _ H.
  case XX: typechecks_atom => //=.
    
Admitted.

Lemma typecheck_rule_fresh s n x:
  fresh (varsU_rule x) <= n ->
  typechecks_rule s x ->
  typechecks_rule s (fresh_rule n x).2.
Proof.
  rewrite/fresh_rule/=freshPU/typechecks_rule !push/=.
  case: x => /= h b /andP[hn bn].
  case Th: typechecks => //[[eh [[|th]|]]]//= Tb.
  have:= typechecks_ren ((fresh_tm n fmap0 h).2) Th.
  set FT:= fresh_tm _ _ _.
  rewrite ren_sig0 => ->/=.
  have:= typechecks_atoms_ren fmap0 _ FT.2 Tb.
  by rewrite cat0f => ->.
Qed.


Lemma typecheck_rules_fresh s r n:
  fresh (v_prog r) <= n ->
  typechecks_rules s r ->
  typechecks_rules s (fresh_rules n r).2.
Proof.
  elim: r n => //=x xs IH n.
  rewrite v_prog_cons !freshPU -andbA !push/= => /and3P[hn bn rs]/andP[tr ts].
  rewrite IH//andbT typecheck_rule_fresh// (leq_trans _ (fresh_rules_sub _ _))//.
  by rewrite freshPU hn.
Qed.

Lemma typechecks_bc p t k s n e0 e1 e2 ex ty:
  typechecks_prog p ->
  fresh (vars_atoms k) <= n ->
  fresh (vars_sigma s) <= n ->
  fresh (vars t) <= n ->
  fresh (domf e0) <= n ->
  tc_subst p e0 s = Some e1 ->
  typechecks p e1 t = Some (e2, ty) ->
  typechecks_atoms p e2 k = Some ex ->
  exists2 er : env,
    typechecks_tree p s ex
    match (bc u p n t s).2 with
    | [::] => KO
    | (s0, r) :: xs => Or None s0 (big_or r xs)
    end k = Some (er + ex) & min_maxS (domf er) n (bc u p n t s).1.
Proof.
  rewrite/bc; case: ifP => [I|/negbFE I]/=TP kn sn tn en.
    move=> /coversE_tc_subst[w-> Hw{e1}]/coversE_typechecks[/=z->Hz{e2}]/coversE_tc_atoms[y-> Hy{ex}].
    by exists fmap0; rewrite //cat0f.
  rewrite !push/= => H1 H2 H3.
  set X := fresh _.
  have:= typecheck_rules_fresh _ TP => /(_ X).
  rewrite {1}/X {1}freshUU leq_max leqnn orbT => /(_ isT) TP'.
  have stn: fresh (vars (deref s t)) <= n.
    apply: leq_trans (fresh_subP (vars_tm_deref_sub _ _)) _.
    by rewrite freshPU (leq_trans _ sn)// freshUU leq_max leqnn orbT.
  have /=[ty' H2' C] := tc_subst_deref H1 H2.
  have Hn : all_min n (v_prog (fresh_rules X (rules p)).2).
    have /= := min_max_fresh_rules X (rules p).
    have nx: n <= X by rewrite /X -!fsetUA freshUU freshP1 leq_max leqnSn.
    move=> /(min_max_leql nx).
    case FF: (fresh_rules _ _).1 => [|nn];last by rewrite min_maxS_all => /andP[H].
    move=> H; apply/forallP => xH.
    by have/andP[]:= forallP H xH.
  have D: vars (deref s t) # domf s .
    by rewrite fdisjoint_sym idempotent_deref_disjoint.
  
  (* apply: typecheck_select . *)
  (* have [x] := typecheck_select s kn sn stn en D TP' Hn H1 H2' H3. *)
  (* move=> ->. *)
  (* move=> ->. *)

  (* move=> //.
  move=> [esel -> [w Hw Mw]]; eexists => //.
  have dew: domf ex # domf w.
    apply: min_max_S_disj (leqnn _) (min_maxS0L _) Mw.
    move: (coversE_tc_subst H1) (coversE_typechecks H2) (coversE_tc_atoms H3).
    move=> [z->/andP[Hz _]][/=x->/andP[Hx _]][y->/andP[Hy _]].
    rewrite !domf_cat !freshPU en (leq_trans (fresh_subP _) kn)//.
    by rewrite (leq_trans (fresh_subP Hx))//(leq_trans (fresh_subP Hz)).
  rewrite Hw domf_cat fsetI_disj_popL// fsetI_domf_restr; eexists => //. *)
Admitted.

(* Lemma typechecks_tree_succ p t k s e0 e1: success t ->
  typechecks_tree p s e0 t k = Some e1 ->
  exists2 e2, match tc_subst p e0 (next_subst s t) with
    | Some e => typechecks_atoms p e k
    | None => None
    end = Some e2 & e2 = e1.[&domf e2].
Proof.
  elim_tree t k s e0 e1 => //=.
  - by move=> _ ->; eexists; rewrite//restrictfT.
  - rewrite !rew_pa; move=> H.
    case tA: typechecks_tree => [ea|]//.
    case tB: typechecks_tree => [eb|]//=.
    case: ifP => //mee[<-{e1}].
    have [z->->] := HA _ _ _ _ H tA.
    eexists; rewrite// mer_catC// restrictf_cat fsetI_domf_restr sub_cat//.
    apply/fmapP => m; rewrite !fnd_restrict.
    case: ifP => //mz.
    case: fndP => //mea; [rewrite in_fnd//|rewrite not_fnd//].
    rewrite ffunE valPE/=; case: fndP => //meb.
    case: fndP => //.
    rewrite/=.
    rewrite domf_restrict. fsubsetIl.
  - rewrite rew_pa.
    case tB: typechecks_tree => [eb|]//=.
    move=> H [<-{e1}].
    have [z->->] := HB _ _ _ _ H tB.
    by eexists; rewrite// fsetI_domf_restr.
  - rewrite !rew_pa => /andP[sa sb].
    rewrite sa/=.
    case tA: typechecks_tree => [ea|]//.
    case tB: typechecks_tree => [eb|]//=.
    case: ifP => //mee [<-{e1}].
    have [z ->->] := HB _ _ _ _ sb tB.
    eexists; rewrite// restrictf_cat fsetI_domf_restr sub_cat//.
    by rewrite domf_restrict fsubsetIl.
Qed. *)

(* Lemma typechecks_tree_succ' p t k s e0 e1: success t ->
  typechecks_tree p s e0 t k = Some e1 ->
  tc_subst p e1 (next_subst s t) = Some e1 /\
  typechecks_atoms p e1 k = Some e1.
Proof.
  elim_tree t k s e0 e1 => //=.
  - case T: tc_subst => [e|]//= _ Tk.
    have:= typechecks_atomsP fmap0 Tk; rewrite cat0f => ->.
    have [w Hw _] := coversE_tc_atoms Tk; subst.
    by rewrite (tc_substP _ T).
  - rewrite !rew_pa; move=> H.
    case tA: typechecks_tree => [ea|]//.
    case tB: typechecks_tree => [eb|]//=.
    case: ifP => //mee[<-{e1}].
    have [H1 H2] := HA _ _ _ _ H tA.
    by rewrite mer_catC//(tc_substP _ H1) (typechecks_atomsP _ H2).
  - by rewrite !rew_pa; apply: HB.
  - rewrite !rew_pa => /andP[sa sb].
    rewrite sa/=.
    case tA: typechecks_tree => [ea|]//.
    case tB: typechecks_tree => [eb|]//=.
    case: ifP => //mee [<-{e1}].
    by have [/tc_substP->/typechecks_atomsP->] := HB _ _ _ _ sb tB.
Qed. *)

Lemma typechecks_tree_step p k t s n e0 e1:
  typechecks_prog p ->
  fresh (vars_atoms k) <= n ->
  fresh (vars_sigma s) <= n ->
  fresh (domf e0) <= n ->
  fresh (vars_tree t) <= n ->
  sld_tree t ->
  (* disj_tree t -> *)
  typechecks_tree p s e0 t k = Some e1 ->
  exists2 ex, typechecks_tree p s e1 (step u p n s t).2 k = Some (ex + e1)
    & min_maxS (domf ex) n (step u p n s t).1.1.
Proof.
  move=> TP.
  elim_tree t s k n e0 e1 => //= kn sn en.
  - by move=> _ _ _; eexists fmap0; rewrite // cat0f.
  - case T: tc_subst => //[e] _ _ Tk.
    have [w Hw _] := coversE_tc_atoms Tk; subst.
    (* rewrite (tc_substP _ T). *)
    (* have:= (typechecks_atomsP fmap0 Tk); rewrite cat0f => ->. *)
    (* by exists fmap0; rewrite//cat0f. *)
    admit.
  - move=>/= F _; case ts: tc_subst => //[e0'].
    case: t F => [|t]/= F.
      move=> H.
      have [w Hw _] := coversE_tc_atoms H; subst.
      admit.
      (* rewrite (tc_substP _ ts). *)
      (* have:= (typechecks_atomsP fmap0 H); rewrite cat0f => ->. *)
      (* by exists fmap0; rewrite//cat0f. *)
    case tt: typechecks => [[e0''[[|pr]|]]|]//= tk.
    rewrite !push/=.
    apply: typechecks_bc ts tt tk => //.
  - rewrite 2!freshPU -andbA => /and3P[an bn smn].
     move=> /= /andP[va]/=.
    case TA: typechecks_tree => [eA|]//; rewrite !push/=.
    have {HA HB}[x ta' mm] := HA _ _ n _ _ kn sn en an va TA; rewrite//.
    have ee := typechecks_tree_min_max kn sn en an TA.
    move=>/orP[/eqP->|]/=.
      case: ifP => //=M[<-{e1}]/=.
      (* have -> : eA + e0 = eA.
        by have [w<-] := tc_tree_ext TA; rewrite -catfA catf2.
      rewrite if_same/= ta'/= mergeable_env_catL mergeable_env_remLA//mergeable_env_refl/=.
      rewrite -catfA catf2; eexists => //.
    move=> bB.
    case TB: typechecks_tree => [eB|]//=.
    have ff := typechecks_tree_min_max kn smn en bn TB.
    case: ifP => // ME [<-{e1}].
    rewrite (fun_if (fun x => typechecks_tree _ _ _ x _))/=.
    exists x => //.
    rewrite (tc_treeP _ TB) if_same (mer_catC ME).
    admit.
  - by rewrite !push/= freshPU => /andP[bn smn]; apply: HB.
  - rewrite 2!freshPU -andbA => /and3P[an bn b0n].
    have k0n: fresh (vars_atoms (B0 ++ k)) <= n .
      by rewrite vars_atoms_cat freshPU b0n.
    move=>/= /andP[va].
    case: ifP => sa; last first.
      move=> /eqP->{B HB bn} ta; rewrite !push/=.
      have ee:= typechecks_tree_min_max k0n sn en an ta.
      have {HA}[x ta' meax] := HA _ _ n _ _ k0n sn en an va ta; rewrite ta'/=.
      rewrite tc_tree_big_and/=.
      case: ifP => sa'; last first.
        by eexists => //; rewrite meax.
      have [w->->]/= := typechecks_tree_succ sa' ta'.
      rewrite mergeable_env_IR//=.
      exists x => //.
      f_equal; apply/fmapP => key.
      rewrite fnd_cat fnd_restrict domf_restrict in_fsetI.
      by case kw: (key \in domf w); rewrite//if_same.
    rewrite !push/= ifT/=; last first.
      by case: ifP; rewrite//=success_cut.
    move=> vb.
    case TA: typechecks_tree => [eA|]//.
    case TB: typechecks_tree => [eB|]//=.
    have ee:= typechecks_tree_min_max k0n sn en an TA.
    have ff:= typechecks_tree_min_max kn (vars_sigma_next_subst an sn) en bn TB.
    case: ifP => //mab[<-{e1}].
    rewrite (fun_if (fun k => typechecks_tree _ _ _ k _)).
    have {HA HB}[x tb' meax] := HB _ _ n _ _ kn (vars_sigma_next_subst an sn) en bn vb TB.
    exists x => //.
    case: ifP => icb; last first.
      rewrite {1}(mer_catC mab) (tc_treeP _ TA).
      admit.
    have [ak Hca [az H]] := tc_tree_cutl va TA; subst.
    rewrite ges_subst_cutl//=.
    rewrite {1}(mer_catC mab) catfA (tc_treeP _ Hca).
    admit. *)
Admitted.

(* Lemma typechecks_tree_prune sP e0 e1 t t' b s cont:
  sld_tree t ->
  typechecks_tree sP s e0 t cont = Some e1 ->
  prune b t = Some t' ->
  exists2 e2, typechecks_tree sP s e0 t' cont = Some e2 &
    e2 = e1.[& domf e2].
Proof.
  elim_tree t e0 e1 t' b s cont => /=.
  - by case: b => //; move=> _ + [<-]/= => ->; eexists; rewrite//restrictfT.
  - by move=> _ + [<-]/= => ->; eexists; rewrite //restrictfT.
  - move=> /andP[vA vB].
    case TA: typechecks_tree => [tA|]//=.
    case TB: typechecks_tree => [tB|]//=.
    case: ifP => vm// [?]; subst.
    case pA: prune => [A'|].
      move=> [<-{t'}]/=.
      have [k->->] := HA _ _ _ _ _ _ vA TA pA.
      rewrite TB/= mergeable_env_IL//=.
      by eexists; rewrite// catf_restrictl fsetI_domf_restr.
    case pB: prune => //[B'][<-{t'}]/=.
    have {}vB : sld_tree B by move/orP: vB => [/eqP->|/spec_base_or[?[?<-]]]//; apply: valid_tree_big_or.
    have [k TB' Hk]/= := HB _ _ _ _ _ _ vB TB pB.
    have [w Hw]/= := tc_tree_ext TA; subst.
    rewrite TB'/= Hk; eexists => //.
    by rewrite restrictf_cat fsetI_domf_restr sub_cat// domf_restrict fsubsetIl.
  - case pB: prune => //=[B'] vB TB [<-{t'}]/=.
    have [k ->->]/= := HB _ _ _ _ _ _ vB TB pB.
    by eexists;rewrite//fsetI_domf_restr.
  move=> /andP[vA].
  case: ifP => //sA; last first.
    move=> /eqP->{B HB}/=.
    case: ifP => //fA TA.
      case PA: prune => [A'|]//=[<-{t'}]/=.
      have [z /[dup]Ha-> Hz] := HA _ _ _ _ _ _ vA TA PA.
      case: ifP => //sA'; last by eexists.
      rewrite tc_tree_big_and /=.
      have [w->->]/= := typechecks_tree_succ sA' Ha.
      rewrite mergeable_env_IR//.
      rewrite Hz catxxI; eexists => //.
      by rewrite fsetI_domf_restr.
    move=> [<-]/=; rewrite sA/=.
    by apply: HA vA TA (failedF_prune _).
  move=> vB.
  case TA: typechecks_tree => //=[eA].
  case TB: typechecks_tree => [eB|]//=.
  case: ifP => //= VM [?]; subst.
  case PB: prune => //[B'|].
    move=> [<-]/=; rewrite sA TA/=.
    have [eB' ->->]/= := HB _ _ _ _ _ _ vB TB PB.
    rewrite !(@mer_catC eA)// mergeable_env_IR//.
    eexists; rewrite // restrictf_cat domf_cat (fsetIsub (fsubsetUr _ _)).
    apply/fmapP => key; rewrite !fnd_cat; case: fndP => // ke0'.
    rewrite 2!fnd_restrict in_fsetU (negbTE ke0') orbF domf_restrict in_fsetI.
    by case: ifP => //=; case: fndP.
  case PA: prune => [A'|]//=[<-]/=.
  have /= [z {}HA Hz] := HA _ _ _ _ _ _ vA TA PA.
  rewrite HA/=; case: ifP => sA'; last first.
    eexists; rewrite// Hz mer_catC// restrictf_cat fsetI_domf_restr.
    by apply/fmapP => k; rewrite fnd_cat (fnd_restrict eB); case: fndP => //.
  rewrite tc_tree_big_and.
  have [w->->]/= := typechecks_tree_succ sA' HA.
  rewrite mergeable_env_IR//.
  rewrite Hz catxxI; eexists => //.
  rewrite mer_catC// restrictf_cat fsetI_domf_restr sub_cat//.
  by rewrite domf_restrict fsubsetIl.
Qed. *)

(* Lemma typechecks_tree_prune' sP e0 e1 t t' b s cont:
  sld_tree t ->
  typechecks_tree sP s e0 t cont = Some e1 ->
  prune b t = Some t' ->
  typechecks_tree sP s e1 t' cont = Some e1.
Proof.
  elim_tree t e0 e1 t' b s cont => /=.
  - case T: tc_subst => [e|]//= _ Tk.
    case: b => //-[<-]/=.
    have:= typechecks_atomsP fmap0 Tk; rewrite cat0f.
    have [w Hw _] := coversE_tc_atoms Tk; subst.
    by rewrite (tc_substP _ T).
  - case T: tc_subst => [e|]//= _.
    case Tt: typechecks_atom => [e'|]//=Tk[<-]/=.
    have:= typechecks_atomsP fmap0 Tk; rewrite cat0f.
    have [w Hw _] := coversE_tc_atom Tt; subst.
    have [z Hz _] := coversE_tc_atoms Tk; subst.
    rewrite {3}catfA (tc_substP _ T) -catfA.
    by rewrite (typechecks_atomP _ Tt).
  - move=> /andP[va bb].
    case tA: typechecks_tree => [ea|]//.
    case tB: typechecks_tree => [eb|]//=.
    case: ifP => //mee[<-{e1}].
    case pA: prune => [A'|].
      move=> [<-{t'}]/=.
      have {}HA := HA _ _ _ _ _ _ va tA pA.
      rewrite {1}mer_catC// (tc_treeP _ HA) (tc_treeP _ tB)/=.
      by rewrite -mer_catC//mergeable_env_refl catf2.
    case pB: prune => //[B'][<-{t'}]/=.
    have {}vB : sld_tree B by move/orP: bb => [/eqP->|/spec_base_or[?[?<-]]]//; apply: valid_tree_big_or.
    have {}HB/= := HB _ _ _ _ _ _ vB tB pB.
    by rewrite (tc_treeP _ HB).
  - by case pB: prune => //=[e]vb tb [<-]/=; apply: HB tb pB.
  - move=> /andP[vA].
    case: ifP => //sA; last first.
      move=> /eqP->{B HB}/=.
      case: ifP => //fA TA.
        case PA: prune => [A'|]//=[<-{t'}]/=.
        have {}HA := HA _ _ _ _ _ _ vA TA PA.
        case: ifP => //sA'.
        rewrite tc_tree_big_and /=HA.
        have [->->]/= := typechecks_tree_succ' sA' HA.
        by rewrite mergeable_env_refl catf2.
      move=> [<-]/=; rewrite sA/=.
      by apply: HA vA TA (failedF_prune _).
    move=> vB.
    case TA: typechecks_tree => //=[eA].
    case TB: typechecks_tree => [eB|]//=.
    case: ifP => //= VM [?]; subst.
    case PB: prune => //[B'|].
      move=> [<-]/=; rewrite sA {1}mer_catC//(tc_treeP _ TA).
      have {}HB := HB _ _ _ _ _ _ vB TB PB.
      by rewrite (tc_treeP _ HB) /= -mer_catC// mergeable_env_refl catf2.
    case PA: prune => [A'|]//=[<-]/=.
    have /={}HA := HA _ _ _ _ _ _ vA TA PA.
    rewrite {1}mer_catC//(tc_treeP _ HA).
    case: ifP => sA'; last first.
      by rewrite mer_catC//(tc_treeP _ HA).
    rewrite tc_tree_big_and.
    have [H1 H2]/= := typechecks_tree_succ' sA' HA.
    rewrite (mer_catC VM)// (tc_substP _ H1) (typechecks_atomsP _ H2).
    by rewrite/= mergeable_env_refl catf2.
Qed. *)



Lemma tc_run p n s tree res k e0 e1 b n':
  fresh (vars_tree tree) <= n -> fresh (vars_sigma s) <= n ->
  fresh (vars_atoms k) <= n -> fresh (domf e0) <= n ->
  sld_tree tree ->
  typechecks_prog p ->
  typechecks_tree p s e0 tree k = Some e1 ->
  runT u p n s tree res b n' ->
  match res with
  | Zero => True
  | One s => exists2 x, tc_subst p e1 s = Some (x+e1) & min_maxS (domf x) n n'
  | Many s' t => exists2 x, 
    typechecks_tree p s e1 t k = Some (x+e1) & min_maxS (domf x) n n'
  end.
Proof.
  move=> +++++++ H.
  elim_run H k e0 e1 => av s1v kv ev va tp ta.
  (* - have [-> _] := typechecks_tree_succ' sA ta. *)
    (* by exists fmap0; rewrite//cat0f. *)
    admit.
  - admit.
     (* have -> := typechecks_tree_prune' va ta NS. *)
    (* by exists fmap0; rewrite// cat0f. *)
  - have [Bv1 s1v1] := vars_tree_step_sub_flow av s1v eA.
    have [] := typechecks_tree_step tp kv _ _ _ _ ta; rewrite//eA/=.
    move=> x Ts M.
    have vv: v0 <= v1 by have:= vars_tree_step_sub u p A v0 s1; rewrite eA.
    have S: fresh (domf e1) <= v1.
      admit.
    have {IH} := IH _ _ _ Bv1 (leq_trans s1v vv) (leq_trans kv vv) S (sld_tree_step va eA) tp Ts.
    case: r rB => //[s|z B'] _ [ex T1 M1].
      rename s into xxxxx.
      (* dentro xxxxx c'è per esempio una variable K = Z, 
         in cui K e Z sono in B\A e x[K] = bool
      *)
      admit.
    
    move=> //.

    

    rewrite eA/= in Ts.
    apply: IH.
    admit.
    (* have [ex ta' [x Hx Mx]] := typechecks_tree_step tp kv s1v ev av va ta; subst.
    rewrite eA/= in Mx, ta'.
    have {}IH := IH _ _ _ Bv1 s1v1 (leq_trans kv vv) (leq_trans ev vv) (sld_tree_step va eA) tp ta'.
    have M1 := typechecks_tree_min_max kv s1v ev av ta.
    case: r rB IH => //[s'|s' B'] rB [ey {}IH [y Hy My]]; rewrite IH; eexists => //.
      rewrite Hy Hx !domf_cat domf_restrict domf_cat.
      have M1':= min_max_leql vv My.
      set X := _ `&` _.
      replace (e1.[&domf y `|` X]) with e1.[&X]; last first.
        apply/fmapP => key; rewrite 2!fnd_restrict in_fsetU orbC.
        case: ifP => //=kx; case: ifP => //=ky.
        by rewrite not_fnd// (fdisjointP_sym (min_max_S_disj (leqnn _) M1 M1') _ ky).
      rewrite{}/X !fsetIUr.
      set X := _ `&` (domf e1.[& _]).
      replace (e1.[& _ `|` _]) with (e1.[&X]); last first.
        apply/fmapP => key; rewrite 2!fnd_restrict in_fsetU orbC.
        case: ifP => //=kX; case: ifP => //=; rewrite in_fsetI => /andP[_ kx].
        by rewrite not_fnd// (fdisjointP_sym (min_max_S_disj (leqnn _) M1 Mx) _ kx).
      rewrite{}/X restrictf_cat restrictf_comp fsetIC domf_restrict.
      rewrite -(domf_restrict e1) -(domf_restrict (e1.[&_])).
      rewrite restrictf_comp fsetI_domf_restr fsetIC catfA.
      eexists => //.
      rewrite domf_cat min_maxU M1' domf_restrict/=.
      by rewrite (min_max_sub (fsubsetIr _ _))// (min_max_leqr _ Mx)// (run_sub rB).
    rewrite Hy Hx !domf_cat domf_restrict domf_cat.
    have M1':= min_max_leql vv My.
    set X := _ `&` _.
    replace (e1.[&domf y `|` X]) with e1.[&X]; last first.
      apply/fmapP => key; rewrite 2!fnd_restrict in_fsetU orbC.
      case: ifP => //=kx; case: ifP => //=ky.
      by rewrite not_fnd// (fdisjointP_sym (min_max_S_disj (leqnn _) M1 M1') _ ky).
    rewrite{}/X !fsetIUr.
    set X := _ `&` (domf e1.[& _]).
    replace (e1.[& _ `|` _]) with (e1.[&X]); last first.
      apply/fmapP => key; rewrite 2!fnd_restrict in_fsetU orbC.
      case: ifP => //=kX; case: ifP => //=; rewrite in_fsetI => /andP[_ kx].
      by rewrite not_fnd// (fdisjointP_sym (min_max_S_disj (leqnn _) M1 Mx) _ kx).
    rewrite{}/X restrictf_cat restrictf_comp fsetIC domf_restrict.
    rewrite -(domf_restrict e1) -(domf_restrict (e1.[&_])).
    rewrite restrictf_comp fsetI_domf_restr fsetIC catfA.
    eexists => //.
    rewrite domf_cat min_maxU M1' domf_restrict/=.
    by rewrite (min_max_sub (fsubsetIr _ _))// (min_max_leqr _ Mx)// (run_sub rB). *)
  - have tb := typechecks_tree_prune' va ta nA .
    have S: fresh (domf e1) <= v0.
      admit.
    apply: IH tb => //.
      by apply: (vars_tree_prune_sub_flow av nA).
    apply: sld_tree_prune va nA.
Qed.