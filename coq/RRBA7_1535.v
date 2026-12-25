(* RRBA7_1535.v — 1 machine-checked BB(7) RRBA proofs (shard 1535) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1535_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RF_0LA0LD_1RB0RB_1RG---_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
