(* RRBA7_1446.v — 1 machine-checked BB(7) RRBA proofs (shard 1446) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1446_00 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LD1LD_1RD0RE_1RA1LB_1RG---_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
