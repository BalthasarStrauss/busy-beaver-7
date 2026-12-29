(* RRBA7_099.v — 1 machine-checked BB(7) RRBA proofs (shard 99) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_099_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0RD_1RA1LE_1LC0LE_1LE1RG_1RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
