(* RRBA7_115.v — 1 machine-checked BB(7) RRBA proofs (shard 115) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_115_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_1RB1LE_1LC0LD_0LG0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
