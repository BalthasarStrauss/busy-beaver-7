(* RRBA7_2454.v — 1 machine-checked BB(7) RRBA proofs (shard 2454) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2454_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE0LG_1RF1LF_1LG1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
