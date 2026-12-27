(* RRBA7_3253.v — 1 machine-checked BB(7) RRBA proofs (shard 3253) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3253_00 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LA0LF_1LE1RB_0LA---_1LG1LC_0LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
