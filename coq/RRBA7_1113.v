(* RRBA7_1113.v — 1 machine-checked BB(7) RRBA proofs (shard 1113) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1113_00 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
