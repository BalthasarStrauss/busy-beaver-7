(* RRBA7_1941.v — 1 machine-checked BB(7) RRBA proofs (shard 1941) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1941_00 : ~halts (TM_from_str "1RB---_1LC0LF_0RF0LD_1LE0LA_1RF1LE_1LB0RG_1LF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
