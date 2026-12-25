(* RRBA7_1672.v — 1 machine-checked BB(7) RRBA proofs (shard 1672) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1672_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RC_0LF1RE_0RC0RC_---1LG_0LA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
