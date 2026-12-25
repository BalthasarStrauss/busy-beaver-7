(* RRBA7_1154.v — 1 machine-checked BB(7) RRBA proofs (shard 1154) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1154_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_1LE1LB_0RF0LG_1LD1RA_0RE0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
