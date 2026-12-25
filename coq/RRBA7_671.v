(* RRBA7_671.v — 12 machine-checked BB(7) RRBA proofs (shard 671) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_671_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_0RC---_1LF0RB_1LG1LE_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_01 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_0RE0RF_1RA1LB_0RG0LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_02 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1LC_1RA0LE_---1LA_1RB0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_1LC0LD_0RA1RF_---0RA_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_04 : ~halts (TM_from_str "1RB1LE_0LC1LF_1LF1RD_0LA1RG_0LF---_1RG1LG_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_05 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_1RE0LF_---1RC_1RG1LB_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_0RA0LF_1RA0LC_0RG1LE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_07 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE0RG_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_0LC---_1LF0LB_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF0LD_1LE1LG_1LF0RA_1LC0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_10 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RA_0RF1LE_1RG0LD_1RF0RG_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_671_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RA_1LE1RG_0RB1LF_1RA0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
