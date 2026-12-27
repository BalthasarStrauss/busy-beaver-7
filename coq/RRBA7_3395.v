(* RRBA7_3395.v — 1 machine-checked BB(7) RRBA proofs (shard 3395) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3395_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LC1LG_1RE1LA_0LA0RB_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
