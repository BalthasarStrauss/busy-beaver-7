(* RRBA7_1234.v — 1 machine-checked BB(7) RRBA proofs (shard 1234) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1234_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_0RC1LF_1RA---_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
