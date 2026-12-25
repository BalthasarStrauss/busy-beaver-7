(* RRBA7_1642.v — 1 machine-checked BB(7) RRBA proofs (shard 1642) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1642_00 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LC1RB_1LE1LC_1RA1LF_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
