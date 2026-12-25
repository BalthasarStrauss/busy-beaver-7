(* RRBA7_266.v — 12 machine-checked BB(7) RRBA proofs (shard 266) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_266_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RA_1LA---_0RG0RF_1LD0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_01 : ~halts (TM_from_str "1RB---_1LC0RB_0LD0RB_1RA1LE_0RG1LF_0LC0LF_0RD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE1LA_1RA0RA_0RE1RE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_03 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LF_---0RD_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_0RA0LA_1LF1RG_1RA0LE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_05 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RA_1LE1RG_0RD0LA_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RB1LG_1LF0LC_1LA0RF_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LF0LC_0RE0RB_0LB1LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RC0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RC_0RC1LE_1LG0LF_1LA0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_10 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1LG_1RA0LE_---1LF_0LC1LA_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_266_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA0RF_1RG0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
