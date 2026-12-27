(* RRBA7_2516.v — 1 machine-checked BB(7) RRBA proofs (shard 2516) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2516_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1RB_1LC---_1LA1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
