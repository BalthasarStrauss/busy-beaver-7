(* RRBA7_1737.v — 1 machine-checked BB(7) RRBA proofs (shard 1737) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1737_00 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_0LE0RC_0RG1RF_1RG---_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
