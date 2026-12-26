(* CTL7D_2282.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2282) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_00 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RD1LC_1LE0RC_0RA1LF_1LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1LD1RC_1RE0LC_0LA1RF_1RG1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_01 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1LC_1LC1LA_1RF0LF_0RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1RC_1RC1RA_1LF0RF_0LB0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_1LE1RG_1RF0LA_1LF0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_1RE1LG_1LF0RA_1RF0RC_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_03 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RB_1LE1LE_1LG1LF_1RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LB_1RE1RE_1RG1RF_1LG---_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_04 : ~halts (TM_from_str "1RB0LE_0RC0LE_0RD1RE_1RE1LD_1RF1LG_1LD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_0LD1LE_1LE1RD_1LF1RG_1RD1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_05 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD0RF_1LE0LE_0LA1LC_---0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD0LF_1RE0RE_0RA1RC_---0LG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_06 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD1LF_1LB1RE_1RA0LF_0LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD1RF_1RB1LE_1LA0RF_0RE0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE1RB_1LA0LF_0LG---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LF_1RE1LB_1RA0RF_0RG---_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2282_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LF_1LE0LG_1RB1LC_1LG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RF_1RE0RG_1LB1RC_1RG---_1RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA---_1RF0LA_1LF0LA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA---_1LF0RA_1RF0RA_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RF_1LE1RB_0LB0LD_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LF_1RE1LB_0RB0RD_1RA1LG_0LC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RE_1LA1RE_0RD1LG_1RE1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LE_1RA1LE_0LD1RG_1LE1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_0LG1LF_1LE0RB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_0RG1RF_1RE0LB_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA1LB_1LA0LA_1LD0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA1RB_1RA0RA_1RD0LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2282_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RB_1LA1LG_0LF1LD_1LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LB_1RA1RG_0RF1RD_1RA0LA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_15 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA0LC_1RF1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RE_0RC---_1RA0RC_1LF1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_16 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LE_0LE1LD_1RF0LC_0RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1RE_0RE1RD_1LF0RC_0LA1LA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_17 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RG1RD_1LE1RB_0LA1LF_1LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LG1LD_1RE1LB_0RA1RF_1RE0RE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_18 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LE1RD_1LG0LF_1RC1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RA_1RE1LD_1RG0RF_1LC1LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_19 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_---0LD_1LA1RF_0LF0LD_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_---0RD_1RA1LF_0RF0RD_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2282_21 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA1LD_1RA---_0RG1LF_1LE0LB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RA1RD_1LA---_0LG1RF_1RE0RB_1LF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_22 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_0LE0LA_1RF0LG_0RB0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LF1RD_0RE0RA_1LF0RG_0LB0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_23 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1LA_1LE1RD_1LF1LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD1RA_1RE1LD_1RF1RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2282_24 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RD0LC_1LE1RD_1RB1LF_1LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0LD0RC_1RE1LD_1LB1RF_1RA0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
