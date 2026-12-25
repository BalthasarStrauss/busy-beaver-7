(* RRBA7_1080.v — 1 machine-checked BB(7) RRBA proofs (shard 1080) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1080_00 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_1RG0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
