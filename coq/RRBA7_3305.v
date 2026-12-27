(* RRBA7_3305.v — 1 machine-checked BB(7) RRBA proofs (shard 3305) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3305_00 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RG_0RF1LE_1RB0LD_1RF0RB_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
