(* RRBA7_1277.v — 1 machine-checked BB(7) RRBA proofs (shard 1277) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1277_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_0RE0LA_1RG1RF_0RG---_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
