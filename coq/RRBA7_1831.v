(* RRBA7_1831.v — 1 machine-checked BB(7) RRBA proofs (shard 1831) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1831_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RB_0LB0LA_0LD1LB_1LG0RC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
