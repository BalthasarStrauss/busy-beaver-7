(* RRBA7_1223.v — 1 machine-checked BB(7) RRBA proofs (shard 1223) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1223_00 : ~halts (TM_from_str "1RB0LG_0RC0LB_0RD1LE_1LC1RD_0LF1LG_0LA---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
