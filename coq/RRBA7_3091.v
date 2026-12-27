(* RRBA7_3091.v — 1 machine-checked BB(7) RRBA proofs (shard 3091) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3091_00 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1RG_1LE0RC_1RF0LD_0LB1RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
