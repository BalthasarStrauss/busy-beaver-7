(* RRBA7_1867.v — 1 machine-checked BB(7) RRBA proofs (shard 1867) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1867_00 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RA_0LC1LE_0LE0LF_1LG1LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
