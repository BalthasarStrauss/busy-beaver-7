(* RRBA7_1660.v — 1 machine-checked BB(7) RRBA proofs (shard 1660) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1660_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RE1LE_1LB1RF_1RD0LD_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
