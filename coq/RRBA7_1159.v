(* RRBA7_1159.v — 1 machine-checked BB(7) RRBA proofs (shard 1159) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1159_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_1RA---_1LF0RA_0RF0LC_0RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
