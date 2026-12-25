(* RRBA7_1999.v — 1 machine-checked BB(7) RRBA proofs (shard 1999) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1999_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RG_0RF0LE_0LC0LE_1RD1RF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
