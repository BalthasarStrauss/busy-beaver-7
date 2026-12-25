(* RRBA7_1360.v — 1 machine-checked BB(7) RRBA proofs (shard 1360) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1360_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1LF_1LC1RA_---1LG_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
