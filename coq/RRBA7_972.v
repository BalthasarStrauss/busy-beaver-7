(* RRBA7_972.v — 17 machine-checked BB(7) RRBA proofs (shard 972) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_972_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RG0LD_1RE0LF_1RA1LA_---1LC_1RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_01 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RA1LD_1LE1LG_0RA0LF_---1LC_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_0RE0LF_1RA0LG_0LB0RE_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1LG_1LC1RF_0LD0LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_04 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB0RF_1LF0RB_1LC1LE_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RE_1LE---_1RA1RG_1LG1LB_1RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RE1LF_1RA1LF_0RB0RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_07 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LE1RD_1RA0RB_1LA0LD_0LC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA---_1LE1LE_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_09 : ~halts (TM_from_str "1RB1RG_1LC---_0RF1LD_1RE0LC_1RA1RD_1RF0RE_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_10 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LE1LD_1LB0RG_1LF---_1RD0RA_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RB_1LF---_0RC1LA_1LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_12 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RG_1LE0LA_0RB1LF_1RA0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_13 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RG_1LE0LA_0RB1LF_1RA0LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_14 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LF_0LE1LA_1RF---_1LD1LG_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_15 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1RD_1LE1LF_0LA1LA_1LD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_972_16 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RG_1LE1RG_0RB1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
