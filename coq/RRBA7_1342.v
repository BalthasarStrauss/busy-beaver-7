(* RRBA7_1342.v — 1 machine-checked BB(7) RRBA proofs (shard 1342) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1342_00 : ~halts (TM_from_str "1RB1RA_1RC1LF_1RD---_1LE0RD_1RF0LE_1LG1LA_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
