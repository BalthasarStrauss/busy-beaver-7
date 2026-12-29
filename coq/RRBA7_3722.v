(* RRBA7_3722.v — 1 machine-checked BB(7) RRBA proofs (shard 3722) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3722_00 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LG1LD_1RD0RA_0LF0RD_1LD1LE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
