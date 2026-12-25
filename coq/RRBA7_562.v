(* RRBA7_562.v — 18 machine-checked BB(7) RRBA proofs (shard 562) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_562_00 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_---0LF_0LA1LB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_01 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD---_1RE0LE_1LF0RA_1LG0LF_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1LA1LD_1LB1LA_0RG1RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_03 : ~halts (TM_from_str "1RB1LC_1LA1RC_0RD0RB_1RE0LE_1LF1LB_0LG1RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_04 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD---_0LE1LA_0RE0LF_1RC0LD_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_05 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LB_1LE0RB_1RE1LF_0LG0RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_06 : ~halts (TM_from_str "1RB0RE_0LC---_0RF1LD_1RE0LA_1RA1RC_1LF0LG_1LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE---_1RF0LF_0RF1RB_0RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_08 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LA0LD_1LE0LD_1LF---_0RB0LG_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RC1LC_---0LB_0RC0RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1RD_1LB0RD_1LD0LF_1RG1RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LA1RF_1RA1LE_0RC1LA_0RG---_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_12 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE0LG_1LB1RE_1LD0LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_13 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RF_1LA1RE_0LA0LB_0RC1LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RG1LD_1LA0LB_1LB1RB_0RD1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_15 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1LC_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_16 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LG1LA_1RE0LA_---1RF_1LB0RF_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_562_17 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1RE0LC_1RF1RD_1RG1RB_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
