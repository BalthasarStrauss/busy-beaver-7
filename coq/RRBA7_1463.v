(* RRBA7_1463.v — 1 machine-checked BB(7) RRBA proofs (shard 1463) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1463_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RA0LD_0RC1LE_1LB1LF_0LG1LC_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
