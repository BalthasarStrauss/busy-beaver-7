(* RRBA7_2057.v — 1 machine-checked BB(7) RRBA proofs (shard 2057) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2057_00 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LG_---1RD_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
