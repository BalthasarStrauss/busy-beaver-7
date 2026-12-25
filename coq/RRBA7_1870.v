(* RRBA7_1870.v — 1 machine-checked BB(7) RRBA proofs (shard 1870) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1870_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LC_1RE0LE_0RB0RF_0LA1RG_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
