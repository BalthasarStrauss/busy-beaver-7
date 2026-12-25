(* RRBA7_1578.v — 1 machine-checked BB(7) RRBA proofs (shard 1578) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1578_00 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RB_0LE---_0LF1LE_1LG0RA_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
