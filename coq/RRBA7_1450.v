(* RRBA7_1450.v — 1 machine-checked BB(7) RRBA proofs (shard 1450) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1450_00 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LG1LC_0LF1RC_1LF0LD_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
