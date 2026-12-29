(* RRBA7_3719.v — 1 machine-checked BB(7) RRBA proofs (shard 3719) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3719_00 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---1RE_0RF1RC_1LG0RG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
