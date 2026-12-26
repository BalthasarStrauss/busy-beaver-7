(* CTL7D_1282.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1282) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_00 : ~halts (TM_from_str "1RB1LG_0RC1LA_0RD---_1LE0LA_1RF1LE_1LB0RE_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_0LD---_1RE0RA_1LF1RE_1RB0LE_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_01 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD0LE_1RE0LG_1LF0RA_---0LB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD0RE_1LE0RG_1RF0LA_---0RB_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_02 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_03 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1LF_1RE0RD_1LE0LC_1LF0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD1RF_1LE0LD_1RE0RC_1RF0LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_04 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD1LF_1LE0LA_1LA0LC_0RB0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD1RF_1RE0RA_1RA0RC_0LB0RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_05 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LA1RD_1RG1LE_---0LF_1RB0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RA1LD_1LG1RE_---0RF_1LB0RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_06 : ~halts (TM_from_str "1RB1LG_0RC1LC_1RD0LA_1LE0RF_1LA1LD_0RC0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1LD0RA_1RE0LF_1RA1RD_0LC0RD_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_07 : ~halts (TM_from_str "1RB1LG_0RC1LD_0RD0LG_1LD0RE_---1RF_1RB1RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_0LD0RG_1RD0LE_---1LF_1LB1LA_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_08 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LB0LD_0RE1LA_1RF0LE_1RC0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RB0RD_0LE1RA_1LF0RE_1LC0LF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_09 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LB1LC_1LA0RE_---1RF_0RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RB1RC_1RA0LE_---1LF_0LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_10 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD0RE_1RC1LF_1RD0LG_---1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RD0LE_1LC1RF_1LD0RG_---1RC_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_11 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RC_1RE1RB_1LB1LF_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LC_1LE1LB_1RB1RF_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_12 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LA_1LB0RB_0LF0LB_1LA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RA_1RB0LB_0RF0RB_1RA0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_13 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LA_1LB0RB_0LF0LB_1LC0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RA_1RB0LB_0RF0RB_1RC0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_14 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_0RA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_15 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_0RA0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_16 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_0LG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_17 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_1RB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_18 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_19 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_1LB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_20 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LG_1LE0RB_1LA---_0LE1LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RG_1RE0LB_1RA---_0RE1RB_1LB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_21 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD1RC_1LE1LB_1LA---_1LD0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD1LC_1RE1RB_1RA---_1RD0RG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_22 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0LB_1RE1LD_1LB0RD_1LG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD0RB_1LE1RD_1RB0LD_1RG1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_23 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0RD_1RE0RC_0LB0LE_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0LD_1LE0LC_0RB0RE_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1282_24 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LA_0RE0LB_1LA0RF_0LC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RA_0LE0RB_1RA0LF_0RC1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
