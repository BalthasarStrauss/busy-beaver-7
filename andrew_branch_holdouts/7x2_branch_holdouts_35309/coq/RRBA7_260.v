(* RRBA7_260.v — 1 machine-checked BB(7) RRBA proofs (shard 260) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RE1 mir=False *)
Lemma rrba_260_00 : ~halts (TM_from_str "1RB0LB_1RC0LB_0RD1RA_0LE1RF_1LB0LF_1RE0RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 40000%N). vm_cast_no_check (eq_refl true). Qed.
