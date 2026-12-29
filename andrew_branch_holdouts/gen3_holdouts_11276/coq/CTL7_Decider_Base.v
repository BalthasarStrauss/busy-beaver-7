(* CTL7_Decider_Base.v — Shared BB(7) CTL/FAR/MitM_CTL framework built on ccz181078/busycoq PR #126 *)
From BusyCoq Require Export Individual72 CTL72.

Ltac check_mirror_id7_ctld :=
  split;
  [intros q s Htr; destruct q, s; cbv in Htr |- *; congruence
  |intros q s w d q' Htr; destruct q, s; cbv in Htr |- *; inversion Htr; subst; reflexivity].

Lemma prove_ctl7_dec_orig : forall (tm : TM) (arg : DeciderParameter),
  decide_nonhalt tm arg = true ->
  ~ halts tm c0.
Proof.
  intros tm arg H.
  rewrite halts_halts'.
  exact (decide_nonhalt_spec tm arg H).
Qed.

Lemma prove_ctl7_dec_mir : forall (tm tm_m : TM) (arg : DeciderParameter),
  Perm (flip tm) tm_m (fun q => q) ->
  decide_nonhalt tm_m arg = true ->
  ~ halts tm c0.
Proof.
  intros tm tm_m arg HP Hdec Hh.
  apply flip_halts in Hh.
  apply (perm_nonhalt _ _ _ A tape0 HP (prove_ctl7_dec_orig tm_m arg Hdec)).
  exact Hh.
Qed.
