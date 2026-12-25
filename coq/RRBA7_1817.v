(* RRBA7_1817.v — 1 machine-checked BB(7) RRBA proofs (shard 1817) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1817_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_1LB1LE_0RF0LC_0LA1RF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
