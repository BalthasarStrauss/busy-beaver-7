(* RRBA7_1433.v — 1 machine-checked BB(7) RRBA proofs (shard 1433) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1433_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1RG_0RB0LE_1RF0LD_0LA---_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
