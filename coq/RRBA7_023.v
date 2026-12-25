(* RRBA7_023.v — 5 machine-checked BB(7) RRBA proofs (shard 23) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_023_00 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_1LE0RB_0LE0LF_1RG1RD_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_023_01 : ~halts (TM_from_str "1RB---_1LC0LB_0LG0RD_1RD1RE_1RF0RA_0RC1LB_1LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_023_02 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_0LB0RF_0RD0RC_1RG1RA_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_023_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1LB1RB_1LF0LF_1LG1RA_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_023_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1LB_0RA1RD_0LB0LF_0RG0LC_0RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
