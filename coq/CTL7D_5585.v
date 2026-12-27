(* CTL7D_5585.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5585) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_00 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1LA0RE_1RD1RF_1RG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1RA0LE_1LD1LF_1LG1LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_01 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA0LF_1LG0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE0RD_1RA0RF_1RG0RE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB1LE_1RE---_0LC0RF_0RG1LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0LB1RE_1LE---_0RC0LF_0LG1RG_0RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_0LD1RA_1LE0RC_1RG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_0RD1LA_1RE0LC_1LG0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_04 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_1RF1RE_0LG1LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_1LF1LE_0RG1RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD0LF_1RB0RE_0LB1RD_0LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_0LD0RF_1LB0LE_0RB1LD_0RD1RG_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LF_0RE1LD_1RB0LD_0LG1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD1RF_0LE1RD_1LB0RD_0RG1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LA0RD_1LF0LC_0LF---_1LD0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RA0LD_1RF0RC_0RF---_1RD0LG_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_08 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0RF_1LE0RG_0LE1RB_1LF0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0LD0LF_1RE0LG_0RE1LB_1RF0LA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RB0LE_1LF1LG_1LA---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_0LB0RE_1RF1RG_1RA---_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_10 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD---_1LE0RG_1RA1LF_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD---_1RE0LG_1LA1RF_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5585_11 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RE_0LA1LF_0RD1RC_1LB1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LE_0RA1RF_0LD1LC_1RB1RC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0RC0LC_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_0LC0RC_0RF---_1LG0LG_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LG0LC_1LF0RB_1RC---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1RG0RC_1RF0LB_1LC---_1LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_14 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LG1LA_0RG1LE_1RF0LC_1RA1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1RG1RA_0LG1RE_1LF0RC_1LA1LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_15 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA0RD_0LG0LE_0RF---_0RB1RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RA0LD_0RG0RE_0LF---_0LB1LF_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_16 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1RA_1LC0LE_1LA0RA_0RB1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1LA_1RC0RE_1RA0LA_0LB1LC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RD_0RF0RB_1LB1LD_1RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LD_0LF0LB_1RB1RD_1LE1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5585_18 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RG_1RE1RB_1LA0LA_1RC---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LG_1LE1LB_1RA0RA_1LC---_1RG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_19 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LG_0RC1RB_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RG_0LC1LB_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_20 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LD_1LF1LE_1RF0LC_0RG1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RD_1RF1RE_1LF0RC_0LG1LE_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_21 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LG1LE_0RB0LA_0LA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LC_1RG1RE_0LB0RA_0RA0LC_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF1LD_0LG0LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_0RF1RD_0RG0RD_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_23 : ~halts (TM_from_str "1RB1LE_0RC1LA_0LD0RD_1LA1RD_1LF1LG_0RD---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0RD0LD_1RA1LD_1RF1RG_0LD---_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5585_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_0LG0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RC_0RC0RF_0RG0RA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
