(* CTL7D_3838.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3838) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_1LA0LC_1RG1RF_1LC1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_1RA0RC_1LG1LF_1RC1LC_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_01 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RD1RC_1LE---_1LA0LE_0RG0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0LD1LC_1RE---_1RA0RE_0LG0RG_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LB_---0RE_1RA1RB_0LD0RC_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LD0RB_---0LE_1LA1LB_0RD0LC_1RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3838_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD1LA_0RE1RD_0LA0RE_1LG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD1RA_0LE1LD_0RA0LE_1RG0RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_04 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_05 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LG0LD_1LE1LD_1LA0RB_1LC0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0RG0RD_1RE1RD_1RA0LB_1RC0LC_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LC_0RA0RG_1RB1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1RC_0LA0LG_1LB1RG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_07 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---0RB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---0LB_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0RG_1LE0LA_1LG1LA_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0LG_1RE0RA_1RG1RA_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3838_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_1RA1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_1LA1LB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_10 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0LG_1LE1LD_0RA0LC_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0RG_1RE1RD_0LA0RC_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1RA_1LE0LE_1LF0LE_0RB1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1LA_1RE0RE_1RF0RE_0LB1RC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RE_1RE0LF_0LA1RB_1LD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0LE_1LE0RF_0RA1LB_1RD0RD_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_13 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RB_1RE0LD_1LA1LC_1LD0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LB_1LE0RD_1RA1RC_1RD0RG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RA_1LE1LD_1LA---_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LA_1RE1RD_1RA---_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_15 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA1LG_1LC---_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA1RG_1RC---_0LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_16 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD1RA_0RE0LD_1LD1LF_0LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0RD1LA_0LE0RD_1RD1RF_0RA---_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_17 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_0LE0LA_0LF1LE_0RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_0RE0RA_0RF1RE_0LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_18 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD1RA_1LE0LA_0LA0LD_1LD---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD1LA_1RE0RA_0RA0RD_1RD---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3838_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LE_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RE_0LG1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_20 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LB_1RA1LE_---0LF_0LA0LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RB_1LA1RE_---0RF_0RA0RG_0LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3838_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG0LD_0RE1LC_0LF1RC_1LA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RG0RD_0LE1RC_0RF1LC_1RA1LB_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_22 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE1LD_0LC0LE_1LA1RE_---0RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE1RD_0RC0RE_1RA1LE_---0LE_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_23 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LA_0LE0RE_1RF1RA_0LC0LA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_---1RA_0RE0LE_1LF1LA_0RC0RA_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3838_24 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_1LA0LG_1RF0LF_1RD1LB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD---_1RA0RG_1LF0RF_1LD1RB_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
