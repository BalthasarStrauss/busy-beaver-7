(* RRBA7_3614.v — 1 machine-checked BB(7) RRBA proofs (shard 3614) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3614_00 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RA_1LC1LE_0LE0LF_1LG1LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
