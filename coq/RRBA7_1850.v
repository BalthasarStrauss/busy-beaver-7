(* RRBA7_1850.v — 1 machine-checked BB(7) RRBA proofs (shard 1850) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1850_00 : ~halts (TM_from_str "1RB1RE_0LC1RE_1LA1LD_1LB0RF_0LD1LG_0RA---_0RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
