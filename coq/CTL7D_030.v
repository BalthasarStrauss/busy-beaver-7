(* CTL7D_030.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 30) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_030_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LB_0RC0LE_1LF0LE_0RB0LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RB_0LC0RE_1RF0RE_0LB0RF_0LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_01 : ~halts (TM_from_str "1RB0LA_0LC0LB_1RF0RD_1RE1RD_1LB0RG_1LA---_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RB_1LF0LD_1LE1LD_1RB0LG_1RA---_1LC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_02 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LF0RD_0RE---_1RF0RF_1LG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RF0LD_0LE---_1LF0LF_1RG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_03 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RG1LD_1LA0LA_---0LF_1RC0LE_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LG1RD_1RA0RA_---0RF_1LC0RE_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_04 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RG1LD_1LA0LD_---0LF_1RC0LE_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LG1RD_1RA0RD_---0RF_1LC0RE_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_05 : ~halts (TM_from_str "1RB0LA_0LC0RC_---1RD_1RE0RG_0LF1LC_1LG1LF_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_---1LD_1LE0LG_0RF1RC_1RG1RF_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_06 : ~halts (TM_from_str "1RB0LA_0LC0RC_---1RD_1RE1LD_0RF1RA_0RG0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_---1LD_1LE1RD_0LF1LA_0LG0LB_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_07 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RG1LD_0LE---_0LF0LE_1RC1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LG1RD_0RE---_0RF0RE_1LC1RB_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE0LD_0RC0LG_0RF0RF_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE0RD_0LC0RG_0LF0LF_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LE0RD_1LC0RF_1LA0LG_1RC1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0RE0LD_1RC0LF_1RA0RG_1LC1RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LG1LD_0RE1LG_0RG1RF_0RC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1RG1RD_0LE1RG_0LG1LF_0LC0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_11 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RA1LD_0RE1LC_0RB1RC_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LA1RD_0LE1RC_0LB1LC_1LG0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_030_12 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RG1LD_0RD1RE_1RA1LE_0RC0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LG1RD_0LD1LE_1LA1RE_0LC0LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_13 : ~halts (TM_from_str "1RB0LA_0LC0RG_---1RD_1RE1LD_0RF1RA_0RG0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LG_---1LD_1LE1RD_0LF1LA_0LG0LB_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_14 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RE_1LA1LF_1RD0RG_1RF1LC_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0RD1LE_1RA1RF_1LD0LG_1LF1RC_1LG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_15 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RF_1RE0LD_1LA1LD_1RG0RA_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LF_1LE0RD_1RA1RD_1LG0LA_1LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_16 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RF_1LE1LG_0LA1LD_1LD0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD1LF_1RE1RG_0RA1RD_1RD0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_17 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RG_1LE0LE_0LA0RF_---1LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD1LG_1RE0RE_0RA0LF_---1RG_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1LE_0LE1RA_1RF0LC_1RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1RE_0RE1LA_1LF0RC_1LF0LA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_19 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0LA_1LE0LB_1LF0LD_1LB1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0RA_1RE0RB_1RF0RD_1RB1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_20 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0LA_1LE0LB_1RF0LD_1LB1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0RA_1RE0RB_1LF0RD_1RB1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_21 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LA1RD_1RG1RE_1LA1LF_1RE0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RA1LD_1LG1LE_1RA1RF_1LE0RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_22 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RF_1LE0LE_1RB0LD_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LF_1RE0RE_1LB0RD_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_23 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD1RA_1LA1LE_0LF1RE_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_0RD1LA_1RA1RE_0RF1LE_1RG0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_030_24 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RF_0LB1RB_0LA1RF_0RG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1LF_0RB1LB_0RA1LF_0LG0LD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
