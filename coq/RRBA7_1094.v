(* RRBA7_1094.v — 1 machine-checked BB(7) RRBA proofs (shard 1094) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1094_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RA1LD_1LE1LF_0LB0RB_1RE0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
