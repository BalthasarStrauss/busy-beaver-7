(* RRBA7_578.v — 12 machine-checked BB(7) RRBA proofs (shard 578) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_578_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RF_1LD1RE_0RC1LA_1LG---_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE1LC_1LF0LD_1RF0RB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LG1LD_0LE0LC_1RA1LF_1RA1RB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_03 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_1LA1LC_0LF0LB_0RB0LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_04 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LA_1LC0RE_1LF0RD_0LB1LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_05 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_1LE0LG_0RA---_1RG0RG_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_06 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LF1LD_0LE1LG_0RB---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_07 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RC0LD_1LB1RE_0RF1LG_0LD0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0RE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF1LA_0LC1RE_1LE0RB_0LA1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RD_1RE0LF_1RA1RC_1LG0LE_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_578_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1RF1RC_1LB1LG_1LF0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
