(* RRBA7_604.v — 11 machine-checked BB(7) RRBA proofs (shard 604) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_604_00 : ~halts (TM_from_str "1RB---_0LC0RC_0RA1RD_1LE0RD_1LG1LF_1RD---_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_01 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RF_0LE1LF_1RE0LD_1LG0RA_0RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_02 : ~halts (TM_from_str "1RB---_1LC1LD_0RE1LA_1LE0LB_0RG1RF_1LB1RE_1LF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LB0RD_1RE1RD_1LF1LG_0RD1LE_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA---_0RE0LG_0RF1RD_1LC0LB_1LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_05 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RD_1RE0LB_1LF---_1RA0LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LG_0LD0RF_0RG1RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_07 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA0RD_1LG1RC_0LF---_0RF1RD_0LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB1LG_1RA1LA_0RA1LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_09 : ~halts (TM_from_str "1RB1RA_0LC0LF_---1RD_1LE0RA_0RC1LF_1LD1LG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_604_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RG_---1LE_1RF1LB_1RA0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
