(* RRBA7_106.v — 1 machine-checked BB(7) RRBA proofs (shard 106) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_106_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0LG---_1RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
