(* RRBA7_1179.v — 1 machine-checked BB(7) RRBA proofs (shard 1179) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1179_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_0RE0LD_1LA1RA_1LB0LC_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
