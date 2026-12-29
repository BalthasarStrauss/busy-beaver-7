(* RRBA7_113.v — 1 machine-checked BB(7) RRBA proofs (shard 113) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_113_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0RD_1LE1RC_1LF0LE_1RD0RG_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
