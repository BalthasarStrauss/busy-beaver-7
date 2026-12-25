(* RRBA7_1521.v — 1 machine-checked BB(7) RRBA proofs (shard 1521) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1521_00 : ~halts (TM_from_str "1RB---_0LC0RG_0LE1RD_1LE0LC_1RB0LF_1LD1LA_1RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
