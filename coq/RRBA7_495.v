(* RRBA7_495.v — 15 machine-checked BB(7) RRBA proofs (shard 495) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_495_00 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA0RE_1LC1LB_1RC1RF_1RG1RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0LF_0LE0LD_0RE1RC_1RA0LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD1LC_1LD0LA_1LF1LD_1LG---_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_0LG0RB_0RA1LD_0LE---_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0LA_0LD0RB_0RD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_05 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RF0LE_0RD0LD_1RB---_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_06 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD---_0RE1RA_1LF0RG_0LB0RG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_07 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RG_1LA0RB_1LF---_0RC0LD_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_08 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_1LB1RC_1LG1LF_---1RA_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LG_0LG---_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_10 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LD1RA_1LE0RG_1LA1LF_0LB0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_11 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RF1LD_1RA1LF_1RA0LB_0LG0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_0LE1RD_1LC1LB_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_13 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LE_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_495_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LD_1LE1LB_1LA0RG_---0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
