(* RRBA7_2319.v — 5 machine-checked BB(7) RRBA proofs (shard 2319) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2319_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1RA_1RE---_1LF1LE_1LB1RF_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2319_01 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RF1RD_1LE0RG_0LF0LD_0RA1RD_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2319_02 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RC_1LA0LE_1RA0LF_0LC1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2319_03 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LF1LA_0LE0RB_---1LC_1LC0LA_0RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2319_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LC_0RF---_1RF0RG_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
