(* RRBA7_1876.v — 1 machine-checked BB(7) RRBA proofs (shard 1876) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1876_00 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LD0LE_1RA1RC_0RC0RG_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
