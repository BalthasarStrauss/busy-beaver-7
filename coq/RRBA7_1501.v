(* RRBA7_1501.v — 1 machine-checked BB(7) RRBA proofs (shard 1501) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1501_00 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD0LC_0RE1RA_0LB1RF_0RG---_0RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
