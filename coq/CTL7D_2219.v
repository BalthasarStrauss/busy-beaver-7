(* CTL7D_2219.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2219) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD1LB_0LB1LE_---1LF_0LC0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LD1RB_0RB1RE_---1RF_0RC0RD_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_01 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LE1RD_1RG1RC_0LF1LB_0RD0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RE1LD_1LG1LC_0RF1RB_0LD0LC_---0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_02 : ~halts (TM_from_str "1RB0LB_1LC1LG_0RD0LB_1LB1RE_1RF0RD_---0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_0LD0RB_1RB1LE_1LF0LD_---0LA_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_03 : ~halts (TM_from_str "1RB0LB_1LC1RC_1RA1RD_0RF1LE_1LA0LD_1RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_1LA1LD_0LF1RE_1RA0RD_1LE1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA0LA_0RF0LA_1RG1LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_---0RD_1LA0RA_0LF0RA_1LG1RG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0LF1RE_1RC0RF_---0LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0RF1LE_1LC0LF_---0RB_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0RA0LC_0LC0RF_1RA---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE1RD_0LA0RC_0RC0LF_1LA---_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_07 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1RC1LB_1RG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1LC1RB_1LG1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_08 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RA_1LE1LB_1RF0LA_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LA_1RE1RB_1LF0RA_1LG1LF_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_09 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD0LE_1LE0RA_0LB1LF_1LC0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD0RE_1RE0LA_0RB1RF_1RC0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_10 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1LA0LE_0RE0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1RA0RE_0LE0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_11 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LA1RD_0RE1RF_0RB1LE_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RA1LD_0LE1LF_0LB1RE_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_12 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LG_1RB0LE_1LC0RE_0RE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RG_1LB0RE_1RC0LE_0LE0RA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_13 : ~halts (TM_from_str "1RB0LB_1RC1RC_1LD1RF_0RE1LE_1RC1LA_0RG1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LC_1RD1LF_0LE1RE_1LC1RA_0LG1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_14 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD---_1LA1RE_0RA0LF_0LG1LE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD---_1RA1LE_0LA0RF_0RG1RE_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_15 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD1LG_0LE1LD_0RF0RG_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD1RG_0RE1RD_0LF0LG_1LG---_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2219_16 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1LC_1LA1RF_1RB1RG_1RD0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD1RC_1RA1LF_1LB1LG_1LD0LC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_17 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LA1RD_1LE1RG_---1LF_1LC0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1RA1LD_1RE1LG_---1RF_1RC0RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_18 : ~halts (TM_from_str "1RB0LC_0LC0RD_0LF1LD_1RE1LA_1LC1RE_0LA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_0RF1RD_1LE1RA_1RC1LE_0RA0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2219_19 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LF1LD_1RE0LA_1LC0RF_1RE1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RF1RD_1LE0RA_1RC0LF_1LE1LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_20 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RB_1LE0RG_0RF0LE_0LG0LB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0LB_1RE0LG_0LF0RE_0RG0RB_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_21 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1LE1LF_1RC1RD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_0RD0LA_1RE1RF_1LC1LD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_22 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1RE_1LA1LF_0RA0RG_0RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1LE_1RA1RF_0LA0LG_0LA0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2219_23 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD1LC_1LA1RE_1RF0RA_---0RG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD1RC_1RA1LE_1LF0LA_---0LG_0RB0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2219_24 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1LE_1LA0RE_0LD0RF_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1RD1RE_1RA0LE_0RD0LF_0LG1LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
