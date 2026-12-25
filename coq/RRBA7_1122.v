(* RRBA7_1122.v — 1 machine-checked BB(7) RRBA proofs (shard 1122) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1122_00 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RE1LD_0RD1LB_1RF---_0RG1RF_1RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
