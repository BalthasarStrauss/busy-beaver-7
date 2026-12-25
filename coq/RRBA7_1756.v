(* RRBA7_1756.v — 1 machine-checked BB(7) RRBA proofs (shard 1756) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1756_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RF_0LG---_1LG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
