(* RRBA7_2284.v — 1 machine-checked BB(7) RRBA proofs (shard 2284) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2284_00 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LA0RD_1LF0RE_1RC1RE_1RE1LB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
