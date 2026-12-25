(* RRBA7_1613.v — 1 machine-checked BB(7) RRBA proofs (shard 1613) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1613_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RD_0RF0LE_0LG1LF_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
