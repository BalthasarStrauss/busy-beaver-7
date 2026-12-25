(* RRBA7_1601.v — 1 machine-checked BB(7) RRBA proofs (shard 1601) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1601_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG1LE_0RE0RF_0LA1LC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
