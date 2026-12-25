(* RRBA7_1479.v — 1 machine-checked BB(7) RRBA proofs (shard 1479) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1479_00 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1RD_1RG0LA_0RB1LD_0RC---_1RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
