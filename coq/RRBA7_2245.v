(* RRBA7_2245.v — 1 machine-checked BB(7) RRBA proofs (shard 2245) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2245_00 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1LD_0RF1LE_1RG0LD_1RF0RG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
