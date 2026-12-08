From HB Require Import structures.
From elpi.apps Require Import derive derive.std.
From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import lang unif.
From det Require Import finmap ctx.
Open Scope fset_scope.

Definition env := {fmap V -> S}.
Definition e2s (e:env) := [fmap x : domf e => S2Tm e.[valP x]].
Definition s2e (s:Sigma) : option env := 
  if [forall x : domf s, Tm2S s.[valP x]] then
    let o x := odflt (b Exp) x in
    Some [fmap x : domf s => o (Tm2S s.[valP x])]
  else None.

Definition pcanceles: pcancel e2s s2e.
Proof.
  move=> s.
  rewrite/s2e; case: ifP => /forallP.
    move=> H; f_equal; apply/fmapP => k.
    case: fndP => //kf; [rewrite in_fnd|rewrite not_fnd//].
    by rewrite !ffunE !valPE cancelsty.
  by move=> [[x xs]]; rewrite ffunE !valPE cancelsty.
Qed.

Definition unif_ty t1 t2 (e:env) : option env :=
  obind s2e (unify true (S2Tm t1) (S2Tm t2) (e2s e)).

Definition deref_env v t (e:env) : env := 
  odflt fmap0 (s2e (deref_sigma v (S2Tm t) (e2s e))).

Definition derefty (e:env) (ty:S) := 
  odflt (b Exp) (Tm2S (deref (e2s e) (S2Tm ty))).

Definition is_env (x : env) := unit.
Lemma is_env_inhab : forall x, is_env x. Proof. exact (fun x => tt). Qed.
Definition env_eqb (x y : env) := x == y.
Lemma env_eqb_correct : forall x, eqb_correct_on env_eqb x. Proof. by move=>??/eqP. Qed.
Lemma env_eqb_refl : forall x, eqb_refl_on env_eqb x. Proof. by move=>?; exact: eqxx. Qed.
Elpi derive.eqbOK.register_axiomx env is_env is_env_inhab env_eqb env_eqb_correct env_eqb_refl.
HB.instance Definition _ : hasDecEq env := Equality.copy env _.


(* Lemma compat_type_arr m m' t1 t2 t1' t2':
  compat_type (arr m t1 t2) (arr m' t1' t2') = 
    [&& m == m', compat_type t1 t1' & compat_type t2 t2'].
Proof. case: m; case: m' => //. Qed.

Lemma compat_type_refl x: compat_type x x.
Proof. elim: x => [[|[]]//|[]//= _ -> _ ->]//. Qed.

Lemma compat_type_trans2 a b c: 
  compat_type a b -> compat_type a c = compat_type b c.
Proof.
  elim: a b c => [[|[]] [[|[]]|]//|];
  move=> []/=f IHf a IHa [[|[]]//|[]f1 a1]//[[|[]]//|[]]//=;
  move=> f2 a2 /andP[/IHf {}IHf /IHa {}IHa]; f_equal; auto.
Qed.

Lemma compat_type_trans : transitive compat_type.
Proof. move=> B A C /compat_type_trans2 ->//. Qed.

Lemma compat_type_comm x y: compat_type x y = compat_type y x.
Proof. by elim: x y => [[|[]][[|[]]|[]]//|] [] f Hf a Ha [[|[]]|[] f1 a1]//=; f_equal. Qed.

Lemma compat_type_comm1 x y: compat_type x y -> compat_type y x.
Proof. by rewrite compat_type_comm. Qed. *)

(* Global Hint Resolve compat_type_refl : core. *)

(* Lemma compat_type_arrP q m a' b':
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
Qed. *)
