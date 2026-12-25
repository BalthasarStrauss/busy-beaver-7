(* RRBA7_1500.v — 1 machine-checked BB(7) RRBA proofs (shard 1500) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1500_00 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LB1RA_1RE---_0RG1LF_0LE0LF_0RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
