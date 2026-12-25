(* RRBA7_2263.v — 1 machine-checked BB(7) RRBA proofs (shard 2263) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2263_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD---_0RA1LE_1RF0LD_1RA1RE_1LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
