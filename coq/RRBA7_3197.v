(* RRBA7_3197.v — 1 machine-checked BB(7) RRBA proofs (shard 3197) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3197_00 : ~halts (TM_from_str "1RB0LF_1LC---_1RA0LD_1LE1LG_1RF0RF_1RC1RE_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
