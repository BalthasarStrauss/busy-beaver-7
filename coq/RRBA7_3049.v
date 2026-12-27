(* RRBA7_3049.v — 1 machine-checked BB(7) RRBA proofs (shard 3049) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3049_00 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_1LE0LF_1RB0LF_0RB1LG_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
