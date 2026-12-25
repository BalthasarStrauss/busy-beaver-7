(* RRBA7_1004.v — 1 machine-checked BB(7) RRBA proofs (shard 1004) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1004_00 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RE0LD_0RB0LF_0RA1RA_---0LG_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
