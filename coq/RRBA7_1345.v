(* RRBA7_1345.v — 1 machine-checked BB(7) RRBA proofs (shard 1345) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1345_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1RA_---1RE_0LE1LC_0RG0RB_1LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
