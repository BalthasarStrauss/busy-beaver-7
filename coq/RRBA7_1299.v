(* RRBA7_1299.v — 1 machine-checked BB(7) RRBA proofs (shard 1299) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1299_00 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RC_0RE0LA_0LF0LA_1LG0RA_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
