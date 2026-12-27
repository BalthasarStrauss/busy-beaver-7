(* RRBA7_2508.v — 1 machine-checked BB(7) RRBA proofs (shard 2508) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2508_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RD_1LF1RE_1RG0RC_0RE1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
