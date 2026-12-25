(* RRBA7_1351.v — 1 machine-checked BB(7) RRBA proofs (shard 1351) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1351_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE---_1LC1LF_1LA1RC_0LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
