(* RRBA7_3085.v — 1 machine-checked BB(7) RRBA proofs (shard 3085) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3085_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RE_1LF1LC_0LF1RC_1LG0LA_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
