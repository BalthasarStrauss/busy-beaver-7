(* RRBA7_1760.v — 1 machine-checked BB(7) RRBA proofs (shard 1760) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1760_00 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LD1RC_1LF1LE_1LA0LD_1LE1LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
