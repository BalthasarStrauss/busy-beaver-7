(* CTL7D_273.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 273) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_1RE1RA_0RB1RF_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_1LE1LA_0LB1LF_1LD1LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_1RE1RA_0RB1RF_1RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_1LE1LA_0LB1LF_1LD1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_0RE---_0RB0LF_1LG0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1LD_0LE---_0LB0RF_1RG0RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_0RE---_0RB0LF_1LG1RC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1LD_0LE---_0LB0RF_1RG1LC_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_---1LE_0RB1LF_0LE0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RG_---1RE_0LB1RF_0RE0RA_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_1LA0LE_1LF1RF_0RB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RG_1RA0RE_1RF1LF_0LB1RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_1LA1LD_0RA0RF_1LF1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RG_1RA1RD_0LA0LF_1RF1LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LF_1RE---_1LA0LE_1RG1LC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD0RF_1LE---_1RA0RE_1LG1RC_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_0RE1LE_0RA1RC_0LG---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA1LD_0LE1RE_0LA1LC_0RG---_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LD_1LA0RE_1LG1LC_0RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0RD_1RA0LE_1RG1RC_0LA1LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RC_1RG0LE_1LA1LA_0LC---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LC_1LG0RE_1RA1RA_0RC---_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RC_1RG0LE_1LA1LA_0RD---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LC_1LG0RE_1RA1RA_0LD---_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RC_1RG0LE_1LA1LA_0RD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LC_1LG0RE_1RA1RA_0LD---_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RF_1LE1LA_1RC0RA_1LG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LF_1RE1RA_1LC0LA_1RG1LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1LA0LE_---0RF_1LC1RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LG_1RA0RE_---0LF_1RC1LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1LA1LE_---0RF_1LC1RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LG_1RA1RE_---0LF_1RC1LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1LA1LE_---1LD_1LC1RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LG_1RA1RE_---1RD_1RC1LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_17 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1LG1LE_0LD1LA_0RC0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LC_1RG1RE_0RD1RA_0LC0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_18 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_1RG0LE_1LA1LA_0RD---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LF_1LG0RE_1RA1RA_0LD---_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_19 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_1RG0LE_1LA1LA_0RD---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LF_1LG0RE_1RA1RA_0LD---_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_273_20 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_1RG0LE_1LA1LA_0RD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LF_1LG0RE_1RA1RA_0LD---_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_0LE0LE_1LA1RA_0RB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LG_0RE0RE_1RA1LA_0LB1LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_1LG0LE_1LA1RA_0RB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LG_1RG0RE_1RA1LA_0LB1LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_23 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LE_1LA0LD_0RB1LC_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD0RE_1RA0RD_0LB1RC_1LG---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_273_24 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LE_1LA0LD_1LB1LC_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD0RE_1RA0RD_1RB1RC_1LG---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
