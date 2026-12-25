(* RRBA7_2101.v — 1 machine-checked BB(7) RRBA proofs (shard 2101) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2101_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RF0LD_1LE1LC_1LF1RC_0RD1RB_0RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
