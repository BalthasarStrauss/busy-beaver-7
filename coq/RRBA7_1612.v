(* RRBA7_1612.v — 1 machine-checked BB(7) RRBA proofs (shard 1612) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1612_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
