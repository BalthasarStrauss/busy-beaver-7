(* RRBA7_1946.v — 1 machine-checked BB(7) RRBA proofs (shard 1946) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1946_00 : ~halts (TM_from_str "1RB1LA_0LC0RD_---1RD_1RE1LF_1LD0RG_0LF1LA_0RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
