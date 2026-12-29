(* RRBA7_085.v — 1 machine-checked BB(7) RRBA proofs (shard 85) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_085_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1LE_1RG1LE_1LA0LE_1RA0RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
