(* RRBA7_3097.v — 1 machine-checked BB(7) RRBA proofs (shard 3097) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3097_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RA_1LA0LB_0RF0RG_1RD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
