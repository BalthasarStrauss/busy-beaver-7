(* RRBA7_1331.v — 1 machine-checked BB(7) RRBA proofs (shard 1331) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1331_00 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE0LD_1RA0RC_1RG1RA_1LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
