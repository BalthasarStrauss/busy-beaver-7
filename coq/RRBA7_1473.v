(* RRBA7_1473.v — 1 machine-checked BB(7) RRBA proofs (shard 1473) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1473_00 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE1RG_0RF0LF_0RG0LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
