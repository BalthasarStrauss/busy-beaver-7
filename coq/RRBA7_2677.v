(* RRBA7_2677.v — 1 machine-checked BB(7) RRBA proofs (shard 2677) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2677_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RA_1LE1RC_---1LF_1LG1LD_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
