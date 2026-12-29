(* RRBA7_3744.v — 1 machine-checked BB(7) RRBA proofs (shard 3744) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3744_00 : ~halts (TM_from_str "1RB1RE_1RC1RB_1RD0RA_1LA---_1LE0LF_1RD1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
