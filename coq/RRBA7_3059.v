(* RRBA7_3059.v — 1 machine-checked BB(7) RRBA proofs (shard 3059) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3059_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0LF_1LE0LE_0RF1LA_0RG1RB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
