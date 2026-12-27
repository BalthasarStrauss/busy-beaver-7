(* RRBA7_3163.v — 1 machine-checked BB(7) RRBA proofs (shard 3163) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3163_00 : ~halts (TM_from_str "1RB0RC_1LC---_1RF1RD_1RC0LE_1LF1LD_1RA1RG_1LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
