(* RRBA7_3241.v — 1 machine-checked BB(7) RRBA proofs (shard 3241) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3241_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RC_0LA1RF_1LD1LE_0RG1RC_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
