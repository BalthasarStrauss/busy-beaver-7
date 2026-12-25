(* RRBA7_378.v — 14 machine-checked BB(7) RRBA proofs (shard 378) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_378_00 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1RG_1RE---_1LF1RC_0RD0LF_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_01 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD---_0RD1RE_1LF1RG_0LD1LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB1LE_0RF0RE_---1LC_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_03 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_---0RE_1LC1LE_1RA0RB_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_04 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LD_1RE1LE_1LC0RF_1RA0RG_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_05 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RB1RG_0RD0LF_0LA0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RB_1LE0RC_---1LF_0LA0LG_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_07 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LG0RD_1LE1LB_1LF---_0RA1LC_0LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LD_1LE1LB_1LA1RD_---0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RA1LD_0LE---_1LF0RG_1LA0LA_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RG_1LA1RA_1LD1LF_0RC0LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_12 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LB0LE_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_378_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD1LD_1LE1RA_1RD1LG_0LB1LF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
