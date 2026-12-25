(* RRBA7_235.v — 19 machine-checked BB(7) RRBA proofs (shard 235) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_235_00 : ~halts (TM_from_str "1RB0LG_0LC0LB_1LF1LD_0RE---_1LD0RF_1RG0RA_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_01 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RF_1LE1RE_1RC0LF_1RA0LG_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_02 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LB_0LE1RC_---1LF_1LG0RE_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LC1LE_1LF0LG_1LA0RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LA_0RB1LE_1RB0LG_1LE---_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB0LD_1LE0LG_1LF0LC_1LA0RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1LE1RD_0LA1LB_0RC0LE_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RG_1LB1RG_1RA0LA_0RB1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_08 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LF1LD_0RB0LA_0LG1LC_0RB---_1RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_09 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LF0RD_1LA0LE_1LC---_1LD0RG_1LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_10 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LA1LC_1RG1RE_0RB0LF_0RD1LF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_11 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RF_1LC0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE0RF_0RF1LA_1RG---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1RF1LA_0RD1RG_1LD0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_15 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA0RE_0LA1LC_1RG0RF_0LC0LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_16 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1LD1RF_0RA0LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_0LC---_1LF1RG_0RE1LA_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_235_18 : ~halts (TM_from_str "1RB1RG_1LC---_1LF1LD_0LE0RF_1LB0RG_1RD0LC_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
