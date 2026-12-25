(* RRBA7_1462.v — 1 machine-checked BB(7) RRBA proofs (shard 1462) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1462_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0LG0RE_0RC1RF_1LD1RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
