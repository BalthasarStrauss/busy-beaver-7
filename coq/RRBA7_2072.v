(* RRBA7_2072.v — 1 machine-checked BB(7) RRBA proofs (shard 2072) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2072_00 : ~halts (TM_from_str "1RB---_1LC1RD_0LF0RD_1LF0RE_0LB1RD_1LG1LD_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
