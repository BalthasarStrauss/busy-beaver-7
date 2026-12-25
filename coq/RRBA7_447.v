(* RRBA7_447.v — 16 machine-checked BB(7) RRBA proofs (shard 447) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_447_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0RD0LA_0LF0LD_1RA0LF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_0LG1LA_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1LA_1LC1RD_1LG1RD_0RB0LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_03 : ~halts (TM_from_str "1RB1LG_1RC1RA_1RD0RG_1LE0LF_---1LD_0RF1LA_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_04 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LE_1LB1RD_0LG1LF_0LA1LB_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0RC_0LE0LF_1LA---_1LG1LB_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_06 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LD_1RF0LG_1LE0RA_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RA_1RB0LE_0LD0LF_1LG0RF_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0RG_1RE---_1LF0LG_1RA1LE_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RF_1LE0LD_1LB1LG_1LD0RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_1RB0LA_1RA0RF_0LC---_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LC1LD_0RA0LF_1LA0LD_1RA1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RF_0LA---_1LA0RG_0LA0LD_1RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_13 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RF1RD_1RE0LE_1RC0LB_0RB0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_14 : ~halts (TM_from_str "1RB1RB_1LC1RG_0RB1LD_1RE0LC_1RF0LF_1RA1RD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_447_15 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE0RB_0LG1RF_1LB0RE_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
