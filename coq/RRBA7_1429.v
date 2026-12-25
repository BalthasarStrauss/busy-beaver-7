(* RRBA7_1429.v — 1 machine-checked BB(7) RRBA proofs (shard 1429) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1429_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1RE---_1LF1LE_1LB1RF_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
