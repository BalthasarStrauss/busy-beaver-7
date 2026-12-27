(* RRBA7_3207.v — 1 machine-checked BB(7) RRBA proofs (shard 3207) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3207_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LD1LD_1LE1LB_1RF1LF_0LE0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
