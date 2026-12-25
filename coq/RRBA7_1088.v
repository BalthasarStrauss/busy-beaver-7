(* RRBA7_1088.v — 1 machine-checked BB(7) RRBA proofs (shard 1088) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1088_00 : ~halts (TM_from_str "1RB1LA_1RC0LG_1LD0RE_1LF1LC_0LD1RC_1LB0LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
