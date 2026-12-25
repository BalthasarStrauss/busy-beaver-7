(* RRBA7_1717.v — 1 machine-checked BB(7) RRBA proofs (shard 1717) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1717_00 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1RE_1LB0RF_1LF1RA_0RG0LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
