(* RRBA7_1796.v — 1 machine-checked BB(7) RRBA proofs (shard 1796) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1796_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_1LE0LD_0LA1LG_0RE0LC_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
