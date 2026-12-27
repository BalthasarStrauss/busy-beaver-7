(* CTL7D_5219.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5219) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_00 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LE1RF_1LG1LF_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RE1LF_1RG1RF_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_1LC0LB_---1RF_0RA1RE_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1RD_1RC0RB_---1LF_0LA1LE_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_1RA1LE_1LC0LC_1RB1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_1LA1RE_1RC0RC_1LB1LD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_03 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1RD_0RG0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1LD_0LG0RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_04 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0RA_---1LE_0LA1RF_0LG0RE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0LA_---1RE_0RA1LF_0RG0LE_0RE1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_05 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1LA1LE_1RA0LF_1LG0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RD1RC_1RA1RE_1LA0RF_1RG0RE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5219_06 : ~halts (TM_from_str "1RB0RE_0RC0RG_0RD1RA_1LD1RA_1RC0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_0LD1LA_1RD1LA_1LC0RF_1RE0RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_07 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD---_1RE1RG_1LF0LB_1RD1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD---_1LE1LG_1RF0RB_1LD1RE_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_08 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD---_1RE1RG_1LF0LB_1RD1LE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD---_1LE1LG_1RF0RB_1LD1RE_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5219_09 : ~halts (TM_from_str "1RB0RE_0RC1RD_0LD0LF_1LE1RG_1RA0LC_1LC1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_0RD0RF_1RE1LG_1LA0RC_1RC1LD_1LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_10 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_1RA0LC_0LA1RF_1RA1LC_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RG1RD_1LA0RC_0RA1LF_1LA1RC_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_11 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LB_0LE0LG_0RA1RB_0LG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RB_0RE0RG_0LA1LB_0RG1LE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_12 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LC_1RA0LB_0RA0RD_1LG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RC_1LA0RB_0LA0LD_1RG0RE_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5219_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LB_1LE0LC_1RF0RF_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RB_1RE0RC_1LF0LF_1LG0LA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB0LG_1RF0RF_0LF0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB0RG_1LF0LF_0RF0LC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1LD_1RA0LG_1RA0LF_0LA---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RF1RD_1LA0RG_1LA0RF_0RA---_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5219_17 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD---_1RB1LD_1RF0LC_0RG0LA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD---_1LB1RD_1LF0RC_0LG0RA_1RC0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_18 : ~halts (TM_from_str "1RB0RF_0LC0RC_---0LD_1LE1LD_1RA1LG_1RA0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_---0RD_1RE1RD_1LA1RG_1LA0LG_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_19 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LA_0LE1LB_1RF0LG_1RC0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RA_0RE1RB_1LF0RG_1LC0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5219_20 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE1LG_0LF1LE_0RG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE1RG_0RF1RE_0LG0RE_1LC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_21 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RG_1LE1RB_1RF1LC_0RD1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LG_1RE1LB_1LF1RC_0LD1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_22 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LG_1LE1RA_0LF0RB_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RG_1RE1LA_0RF0LB_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5219_23 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_0RG1RE_1LB1RC_1LF1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_0LG1LE_1RB1LC_1RF1RB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5219_24 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1RD_0RA1LE_0LG0LB_1RF1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1LD_0LA1RE_0RG0RB_1LF1LC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
