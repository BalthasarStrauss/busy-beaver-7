(* CTL7D_3834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB0LF_1RC0RB_---1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB0RF_1LC0LB_---1RG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3834_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD---_1LE0RA_1LF1LE_0LB1LD_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD---_1RE0LA_1RF1RE_0RB1RD_0RD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_02 : ~halts (TM_from_str "1RB1LC_1LB0RC_1LF1RD_0RE0RG_1LA---_0LD0LE_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LC_1RF1LD_0LE0LG_1RA---_0RD0RE_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LA1RA_0RD0LF_1RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RA1LA_0LD0RF_1LD1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_0RG0RE_1LC1RA_1RE0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_0LG0LE_1RC1LA_1LE0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_05 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LG1LD_0LE0LB_0RF0LE_1LA0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0RG1RD_0RE0RB_0LF0RE_1RA0LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_06 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LE1LD_0LC0RB_1LA0RB_1RG1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RE1RD_0RC0LB_1RA0LB_1LG1LE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_07 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LC0LD_0RG1LE_1LF0RA_1LD---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RC0RD_0LG1RE_1RF0LA_1RD---_0LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_08 : ~halts (TM_from_str "1RB1LC_1RC0RD_1RD1LF_1RE0LD_0LF0RC_1LG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1LD1RF_1LE0RD_0RF0LC_1RG1RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_09 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LC0RA_1RF1LB_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RC0LA_1LF1RB_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_10 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0RF_1LE0LG_0LA1LB_1RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0LF_1RE0RG_0RA1RB_1LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_11 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0RF_0LA1LE_---0LF_1LD0LG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD0LF_0RA1RE_---0RF_1RD0RG_1RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LA1LA_0RF1RG_1RD0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RA1RA_0LF1LG_1LD0LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_13 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_1LB1LE_0LF0LA_---0LG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_1RB1RE_0RF0RA_---0RG_0LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_14 : ~halts (TM_from_str "1RB1LD_0LC1LE_0LD1LC_1RE0RF_1RA0RE_---0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_0RD1RC_1LE0LF_1LA0LE_---0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_15 : ~halts (TM_from_str "1RB1LD_0RC0LC_0LD1RA_1RE0LF_0LA0RB_1LG1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RC_0RD1LA_1LE0RF_0RA0LB_1RG1RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_16 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RF_1LD1LE_1LB---_1RG0RF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LF_1RD1RE_1RB---_1LG0LF_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_17 : ~halts (TM_from_str "1RB1LD_0RC0LG_0LD1RF_1LD1LE_1LB0LA_1RE0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_0RD1LF_1RD1RE_1RB0RA_1LE0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_18 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LA0LE_0LA1LD_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RA0RE_0RA1RD_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_19 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LC0LA_1LA0LA_0RC1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RC0RA_1RA0RA_0LC1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_20 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RE_1LE0LA_1RF0LD_1RG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LE_1RE0RA_1LF0RD_1LG0LB_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_21 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD---_0RE1LF_1RF0LC_1RG0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD---_0LE1RF_1LF0RC_1LG0RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3834_22 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0LC_1LE1RC_0LG0LF_0LA0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD0RC_1RE1LC_0RG0RF_0RA0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_23 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LA_1LA1RC_1RG0RF_1RB0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RA_1RA1LC_1LG0LF_1LB0RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3834_24 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0LA_1RE0LF_1LA0RB_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0RA_1LE0RF_1RA0LB_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
