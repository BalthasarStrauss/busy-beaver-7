(* RRBA7_835.v — 16 machine-checked BB(7) RRBA proofs (shard 835) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_835_00 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD---_1LD0LE_1LF1RC_0RG0RA_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0RA1LC_1RF1RC_1LE0RG_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LG1LD_0RE1LA_1RA1RF_1LA---_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LC1RD_0RF1LE_0RF1LA_1RG1LC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LE_1RB1RC_0RF1RB_1RF0RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RE_0LA1RG_1RC0LF_0RA1RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LD1LD_0RE1LG_1RE0RF_1RA1RG_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB---_1LF1RE_0LB0RA_0RD1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0LC---_0RB0RF_0RG1RE_0LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LG1RC_1RF0LD_1LG0RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_10 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LE1LD_1LE0RA_1LA1LC_---0RG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_11 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1RD_1RC0LE_0RF1LD_1LE1RG_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_12 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LD1LB_1LE1RG_1LF1LF_1LA0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_13 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA1RG_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_14 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF1LA_1LE0RB_1LG1LD_---0LE_1RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_835_15 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RA_1LE0RG_0RB1LF_1RA0LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
