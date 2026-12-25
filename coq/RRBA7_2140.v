(* RRBA7_2140.v — 1 machine-checked BB(7) RRBA proofs (shard 2140) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2140_00 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RE_1LB0LA_0LD0RF_1RG---_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
