(* RRBA7_1944.v — 1 machine-checked BB(7) RRBA proofs (shard 1944) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1944_00 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0LA_1RE1LD_1LD1RF_1RG0RE_1LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
