(* RRBA7_3747.v — 1 machine-checked BB(7) RRBA proofs (shard 3747) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3747_00 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD1RD_1RE1RD_0LF0RD_0LG1LB_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
