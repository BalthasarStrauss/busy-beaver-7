(* RRBA7_4264.v — 1 machine-checked BB(7) RRBA proofs (shard 4264) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4264_00 : ~halts (TM_from_str "1RB0RD_1LC---_1RD1LC_0RF1LE_0RC0LC_1RB1RG_0RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
