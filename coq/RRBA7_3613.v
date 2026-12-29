(* RRBA7_3613.v — 1 machine-checked BB(7) RRBA proofs (shard 3613) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3613_00 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD0LA_0LE0RC_0RF1LF_1LA0RG_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
