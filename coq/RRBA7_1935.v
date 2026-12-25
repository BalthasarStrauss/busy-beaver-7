(* RRBA7_1935.v — 1 machine-checked BB(7) RRBA proofs (shard 1935) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1935_00 : ~halts (TM_from_str "1RB1RF_1LC---_0RD1RD_1LE0RC_0LE1RF_1LG1RA_1RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
