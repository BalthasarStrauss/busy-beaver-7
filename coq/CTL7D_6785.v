(* CTL7D_6785.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6785) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6785_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_0RC1LC_1RF1LA_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_0LC1RC_1LF1RA_0LG1LB_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_01 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LC1LA_1RB0RE_0RG1RF_1LB0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1RC1RA_1LB0LE_0LG1LF_1RB0LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1LE_1RF0LG_1RA0RD_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1RE_1LF0RG_1LA0LD_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_03 : ~halts (TM_from_str "1RB1LE_0RC0LA_0RD0RD_1RE---_1RF1LG_1LA0RA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_0LD0LD_1LE---_1LF1RG_1RA0LA_0RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_04 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LB0RD_1RE---_1RF1LG_1LA0RA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RB0LD_1LE---_1LF1RG_1RA0LA_0RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_05 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LB0RD_1RE---_1RF1LG_1LA0RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RB0LD_1LE---_1LF1RG_1RA0LA_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_06 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1RE0LE_1RF1LD_1LA0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1LE0RE_1LF1RD_1RA0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_07 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1RE0LE_1RF1LD_1LA0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1LE0RE_1LF1RD_1RA0LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD1LF_1RE1LA_1RF1RC_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_0LD1RF_1LE1RA_1LF1LC_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_09 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD0LF_1LA1RG_1LA0LG_0LA---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD0RF_1RA1LG_1RA0RG_0RA---_1LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LE_1LD1LA_0LF0RC_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RE_1RD1RA_0RF0LC_1LG1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LB_1RG1LF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RB_1LG1RF_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LG_1LD1LA_0LC0LF_---1RB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RG_1RD1RA_0RC0RF_---1LB_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RF_0LA1LE_1RB0LB_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LF_0RA1RE_1LB0RB_0LG1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_1LA1RD_0LD1LB_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_1RA1LD_0RD1RB_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_1RE1LA_1RC1RG_0RE---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_1LE1RA_1LC1LG_0LE---_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_16 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LB_0RG1RE_0RE1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LD0RB_0LG1LE_0LE1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_17 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LB_1LC1RE_0RF1RG_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LD0RB_1RC1LE_0LF1LG_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_18 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_0LG0RF_0RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_0RG0LF_0LA1LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1LA_1LD0RB_1RF0LE_1LC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1RA_1RD0LB_1LF0RE_1RC0LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6785_20 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LB_0RF0RA_0LC0LG_1RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RB_0LF0LA_0RC0RG_1LA1LF_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_21 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_1RE1LE_0LA0RB_1RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LF_1LE1RE_0RA0LB_1LA1LG_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6785_22 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RF_0LA0RB_---1LD_0RG1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD1LF_0RA0LB_---1RD_0LG1LA_1RD0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_23 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RF_1RA1LE_1LG1LA_0LA0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LF_1LA1RE_1RG1RA_0RA0RD_---0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6785_24 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RA_0LA0LF_1LC1LC_---1LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LA_0RA0RF_1RC1RC_---1RD_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
