(* CTL7D_6608.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6608) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LA0RG_1LE0RD_1RF1LB_1RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_0RA0LG_1RE0LD_1LF1RB_1LD0RE_1LF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_01 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RF_1LE1LD_1RF1LA_---0RA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0RA0LF_1RE1RD_1LF1RA_---0LA_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6608_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RD1LC_1RD1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0LD1RC_1LD1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_03 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_1RB0LA_0LF1LB_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RC0LB_1LB0RA_0RF1RB_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_1RB0LA_0LF1RE_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RC0LB_1LB0RA_0RF1LE_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_1RC0RA_1RG0LF_1LB1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RB_1LC0LA_1LG0RF_1RB1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1RB_1LA0RF_1LG1LD_0LB0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1LB_1RA0LF_1RG1RD_0RB0LB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0LD_1LB---_1LA0RG_1LC0RB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE0RD_1RB---_1RA0LG_1RC0LB_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1RC0LA_1LC0RG_1RA---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1LC0RA_1RC0LG_1LA---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LB_1RE0RF_1LF0LA_0RB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RB_1LE0LF_1RF0RA_0LB0RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6608_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RD_0RA0LA_0RB0LB_0LE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LD_0LA0RA_0LB0RB_0RE0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RA_1LE1RE_0LA0RF_1LE---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LA_1RE1LE_0RA0LF_1RE---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6608_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_1LA1RE_1LF0LD_---1LD_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_1RA1LE_1RF0RD_---1RD_0LC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RG_1LE0RA_1LF1RF_0LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LG_1RE0LA_1RF1LF_0RA0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_14 : ~halts (TM_from_str "1RB0LF_1LC---_1RB1LD_1RE0RC_1LF0RE_1RG0LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LB1RD_1LE0LC_1RF0LE_1LG0RA_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE0RD_---1RC_1LA0RB_1LG0LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE0LD_---1LC_1RA0LB_1RG0RF_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6608_16 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0RD_1RB1RE_1LA1RG_0LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0LD_1LB1LE_1RA1LG_0RE0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6608_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_0RG1RE_1RC0RB_0RB0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA1LD_0LG1LE_1LC0LB_0LB0RE_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_18 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RF_0LA0RE_1RF1LC_0RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD1LF_0RA0LE_1LF1RC_0LA1RG_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_19 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LE0RD_1LB0RC_1RD0LF_1RD0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RE0LD_1RB0LC_1LD0RF_1LD0RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_0LD1LB_1RE0RA_0RF0RD_1RA0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_0RD1RB_1LE0LA_0LF0LD_1LA0LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA0LD_1LF0RB_0LB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA0RD_1RF0LB_0RB0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_22 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0RA_0LE1RG_0RF1RB_1LG---_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0LA_0RE1LG_0LF1LB_1RG---_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6608_23 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1LD_0LE1RD_1LF0LA_1RA1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RG1RD_0RE1LD_1RF0RA_1LA1RB_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6608_24 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD1RD_0RA0RE_---1RF_1LG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_1RD1LD_0LA0LE_---1LF_1RG0RG_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
