(* RRBA7_3388.v — 1 machine-checked BB(7) RRBA proofs (shard 3388) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3388_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RD1RC_1LE1RF_1RB0LD_0LE---_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
