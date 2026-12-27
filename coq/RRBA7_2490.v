(* RRBA7_2490.v — 1 machine-checked BB(7) RRBA proofs (shard 2490) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2490_00 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_0LF1LE_1RA0LD_1RG0RD_0RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
