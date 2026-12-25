(* RRBA7_1866.v — 1 machine-checked BB(7) RRBA proofs (shard 1866) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1866_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LD1LC_1RE1LB_0RF0RE_1RB1RG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
