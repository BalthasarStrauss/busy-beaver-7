(* RRBA7_1640.v — 1 machine-checked BB(7) RRBA proofs (shard 1640) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1640_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RG_1LE0LD_1RF1LB_1RF1LE_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
