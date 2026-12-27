(* RRBA7_2464.v — 1 machine-checked BB(7) RRBA proofs (shard 2464) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2464_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LE---_0RF1LA_1RF0RB_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
