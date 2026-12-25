(* RRBA7_628.v — 22 machine-checked BB(7) RRBA proofs (shard 628) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_628_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0RG0LF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LB1LD_1LE0LF_1RF1LB_1RB0RG_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_02 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA0RD_0RB1RE_1LF1RD_1LB1LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LF_1RE---_1LC0RB_0RB1LG_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_04 : ~halts (TM_from_str "1RB0RD_0LC0LE_0LD1LC_1RD0RA_0RA1LF_1LG---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_05 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LG0RA_0LE1RC_1LF---_0LB0LA_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_06 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RE_0LE0LA_1LF0LD_0RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LC1RF_1LF0RA_1LG0LC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_08 : ~halts (TM_from_str "1RB0LF_0LC1LB_---0RD_1RE1RF_1LA1RG_1LD0LG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_09 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---0RB_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF0LD_1LE1RG_0LC0LE_0RG0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_11 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RB_---1LE_1LF1LB_---0LD_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB1LG_0RF---_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_13 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1RB_1LE0LC_1LG0LF_1LD0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_14 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LG0LD_1LE---_1LF0LB_1LA0LB_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE1LD_1RE0LA_1RA1LA_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_16 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_1RC1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_0RA1LC_1RF1RC_0LD1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_18 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RE_1LB0RA_0RE1RD_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_19 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RE1LD_1RA0LE_0RG1RF_0LC0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_20 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LE0LD_1RA1RD_0LG0LC_---1RG_1LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_628_21 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD0RA_1RC0LE_1LF1LG_1LC0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
