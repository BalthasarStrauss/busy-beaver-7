(* RRBA7_1948.v — 1 machine-checked BB(7) RRBA proofs (shard 1948) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1948_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LA_0RE0RD_1LD1RF_1RA1RC_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
