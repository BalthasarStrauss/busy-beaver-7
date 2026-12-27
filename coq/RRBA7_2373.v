(* RRBA7_2373.v — 1 machine-checked BB(7) RRBA proofs (shard 2373) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2373_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LE1LD_1LC1LA_0RF1LF_1RA1RC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
