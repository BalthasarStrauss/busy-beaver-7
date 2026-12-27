(* RRBA7_3153.v — 1 machine-checked BB(7) RRBA proofs (shard 3153) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3153_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0LA_1LE---_0RF1LA_1RG1LD_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
