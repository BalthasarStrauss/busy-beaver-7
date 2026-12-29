(* RRBA7_214.v — 1 machine-checked BB(7) RRBA proofs (shard 214) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_214_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF0RF_0LG---_1RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
