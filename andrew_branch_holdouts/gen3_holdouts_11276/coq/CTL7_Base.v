(* CTL7_Base.v — Shared BB(7) Two-Sided MitM-CTL framework built on ccz181078/busycoq PR #126 *)
From BusyCoq Require Export CTL72.

Definition sym_id (x : Sym) : Uint63.int :=
  match x with
  | S0 => int0
  | S1 => int1
  end.

Definition n_sym : Uint63.int := N_to_int 2.

Definition mitmdfa7_warmup_check (tm : TM) (simT maxT maxS : N) (ldfa rdfa : list N) : bool :=
  match DHTMFromTM.DHTM.DH_cconfig_steps tm DHTMFromTM.DHTM.cc0 simT with
  | inl c =>
    let cfg := {|
      Ctx_MITMDFA.ldfa := list_N_to_array_int ldfa;
      Ctx_MITMDFA.rdfa := list_N_to_array_int rdfa;
      Ctx_MITMDFA.sym_id := sym_id;
      Ctx_MITMDFA.n_sym := n_sym;
    |} in
    CTL_MITMDFA.CTL_decide_nonhalt tm c cfg (N_to_int maxS) (maxT * 100)
  | inr _ => false
  end.

Lemma prove_mitmdfa7_warmup :
  forall tm simT maxT maxS ldfa rdfa,
    mitmdfa7_warmup_check tm simT maxT maxS ldfa rdfa = true ->
    ~halts tm c0.
Proof.
  intros tm simT maxT maxS ldfa rdfa H.
  unfold mitmdfa7_warmup_check in H.
  rewrite halts_halts'.
  apply DHTMFromTM.map_nonhalt.
  pose proof (DHTMFromTM.DHTM.DH_cconfig_steps_spec tm DHTMFromTM.DHTM.cc0 simT) as H0.
  destruct (DHTMFromTM.DHTM.DH_cconfig_steps tm DHTMFromTM.DHTM.cc0 simT); try congruence.
  rewrite <-DHTMFromTM.DHTM.halts_halts'.
  eapply DHTMFromTM.DHTM.evstep_nonhalt; eauto. clear H0.
  rewrite DHTMFromTM.DHTM.halts_halts'.
  rewrite <-CTL_MITMDFA.TM.halts_halts'.
  exact (CTL_MITMDFA.CTL_decide_nonhalt_spec _ _ _ _ _ H).
Qed.
