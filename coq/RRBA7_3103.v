(* RRBA7_3103.v — 1 machine-checked BB(7) RRBA proofs (shard 3103) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3103_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RD_1LE1RB_1RA0LB_1LC1LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
