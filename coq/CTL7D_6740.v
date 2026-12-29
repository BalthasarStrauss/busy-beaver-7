(* CTL7D_6740.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6740) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LD_1LE0LC_1RA0RF_0RA---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RD_1RE0RC_1LA0LF_0LA---_0RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD1LB_1RC1RE_0RF1LG_---1RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0RD1RB_1LC1LE_0LF1RG_---1LG_0LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_02 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LD1LB_1RE1LG_---1RF_1LG1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RD1RB_1LE1RG_---1LF_1RG1LA_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_03 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RB0LD_1LE0LF_1RA0RG_1LD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LB0RD_1RE0RF_1LA0LG_1RD0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_04 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RD0RB_1RB0LF_1LG---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LD0LB_1LB0RF_1RG---_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1LF_1RB1RG_0RB0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LE0RD_0RC1RF_1LB1LG_0LB0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD0LC_1RE0RE_1LG1RF_1LB---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD0RC_1LE0LE_1RG1LF_1RB---_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LD_1LE0LC_1RA0RF_0RA---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RD_1RE0RC_1LA0LF_0LA---_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_08 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0RG1RA_1RD0RF_0RC0LC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0LG1LA_1LD0LF_0LC0RC_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LC1LD_1RB1RA_---0RF_0RC0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RC1RD_1LB1LA_---0LF_0LC0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RB_1LE0LC_0RF1LG_1LB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LB_1RE0RC_0LF1RG_1RB1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_11 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LC1LD_1RF1RA_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RC1RD_1LF1LA_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_12 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0LA_1LE0LD_1RA1RF_0LB0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD0RA_1RE0RD_1LA1LF_0RB0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_13 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LC1LD_1RB1RA_---0RF_0RC0LC_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RC1RD_1LB1LA_---0LF_0LC0RC_0RD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_14 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE0RF_0LB1LF_1RA0LG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE0LF_0RB1RF_1LA0RG_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_15 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1RG1RA_---0RF_0RC0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1LG1LA_---0LF_0LC0RG_0RF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_16 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RF_1LD1LA_0RG1LB_---0LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD1LF_1RD1RA_0LG1RB_---0RA_0LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_17 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1RE0LC_1RF0LA_1RG1RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1LE0RC_1LF0RA_1LG1LD_1LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_18 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LD1LC_1RE0LB_0RF1RE_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RA_1RD1RC_1LE0RB_0LF1LE_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_19 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1RA1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1LA1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_20 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_1RE0LB_1LF1RE_1RA1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RD1RC_1LE0RB_1RF1LE_1LA1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_21 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA0RD_1RE---_1LF1RG_1LB0LF_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LA0LD_1LE---_1RF1LG_1RB0RF_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_22 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA0RD_1RE1LG_1LF1RD_1LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LA0LD_1LE1RG_1RF1LD_1RB0RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6740_23 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA1LD_1LC0LD_0RG1RA_1LB1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA1RD_1RC0RD_0LG1LA_1RB1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6740_24 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA0RD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA0LD_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
