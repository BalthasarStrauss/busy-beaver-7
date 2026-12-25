(* RRBA7_1823.v — 1 machine-checked BB(7) RRBA proofs (shard 1823) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1823_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
