(* RRBA7_533.v — 17 machine-checked BB(7) RRBA proofs (shard 533) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_533_00 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0RC_0LE0LF_1RC1LD_---1LG_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_01 : ~halts (TM_from_str "1RB1LD_1LC---_0RE0LD_0LC0LA_0RF1RG_1LD1RE_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_02 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LC1LD_0RA1LF_1RA0LB_1RA0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_03 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RG_1LE1LD_0RF0LE_1LE1RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_04 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LA_0RF0RE_1RC1RB_1LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_0LE0LC_1LA1RF_0RD1RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RG_---0RA_1LF0LA_1LB1LA_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1RC_1LE0LC_1LC1LF_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1LE1RA_0RD0LG_1LD0RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1RE1RG_1LA1RA_0LF1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_10 : ~halts (TM_from_str "1RB1LB_0LC1RE_---0LD_1LA0LF_1LD0RG_1LG0RF_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_11 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RF_1RE---_1RF0RE_1LB1RB_1RG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_12 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RE1LD_1RA0LC_1RF1LB_1RG0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA0LD_1RE1LG_1LF1RE_---1LC_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_14 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD0RB_1RE1LG_0RF1LA_---1RB_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_15 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0LB_1RE0RB_1RF---_1LG1RD_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_533_16 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RC1RB_1LF0RB_1LC1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
