(* CTL7D_640.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 640) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_00 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD0RA_0LB0LE_1RF0LE_0RG---_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD0LA_0RB0RE_1LF0RE_0LG---_1RG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_01 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD0RB_0LE0LD_1RF1LC_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD0LB_0RE0RD_1LF1RC_1LG0RE_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_02 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD0RB_0LE0LD_1RF1LC_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD0LB_0RE0RD_1LF1RC_1LG0LC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_03 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD1RF_0LE0LD_1RF1LC_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD1LF_0RE0RD_1LF1RC_1LG0RE_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_04 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD1RF_0LE0LD_1RF1LC_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD1LF_0RE0RD_1LF1RC_1LG0LC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_05 : ~halts (TM_from_str "1RB0RE_0RC1LE_0RD0LF_1RE1RG_1LB1RA_1LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_0LD0RF_1LE1LG_1RB1LA_1RC0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_06 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD---_0LE0LB_1RG1LF_0RA1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD---_0RE0RB_1LG1RF_0LA1RD_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_07 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD1LE_1LE0LF_1RA0LD_1LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD1RE_1RE0RF_1LA0RD_1RG1RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_08 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD0RA_1LE1LD_1RA0LB_0LC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_0RD0LA_1RE1RD_1LA0RB_0RC1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_09 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1LE_1LE0LF_1RA0LD_1LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1RE_1RE0RF_1LA0RD_1RG1RD_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_10 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RD_1RA0LD_0LC1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LD_1LA0RD_0RC1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_11 : ~halts (TM_from_str "1RB0RE_0RC1LF_1RD0LA_1LE1LA_0LF1RB_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1LD0RA_1RE1RA_0RF1LB_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_12 : ~halts (TM_from_str "1RB0RE_0RC1LF_1RD0RG_1LE0LD_1RA0LD_0LB0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1LD0LG_1RE0RD_1LA0RD_0RB0RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_13 : ~halts (TM_from_str "1RB0RE_0RC1LG_0RD1LA_1RE---_0LF1RA_0LC1LA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0LD1RA_1LE---_0RF1LA_0RC1RA_1RF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_14 : ~halts (TM_from_str "1RB0RE_0RC1LG_0RD1LA_1RE---_0LF1RA_0LC1LB_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0LD1RA_1LE---_0RF1LA_0RC1RB_0LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_15 : ~halts (TM_from_str "1RB0RE_0RC1LG_0RD1RG_1RE---_0LF1RA_0LC1LA_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0LD1LG_1LE---_0RF1LA_0RC1RA_0RF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_16 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LC0LD_1LE0LF_1RA1LE_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RC0RD_1RE0RF_1LA1RE_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_17 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0LA_1RC1LA_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0RA_1LC1RA_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_18 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0RB_1LA---_0LD0LF_1LC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0LB_1RA---_0RD0RF_1RC---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_19 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0RB_1LA---_0LD0LF_1LC1LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0LB_1RA---_0RD0RF_1RC1RB_0RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_20 : ~halts (TM_from_str "1RB0RE_0RC1LG_1RD1RB_0RE0RB_1LF1LA_0LA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1LD1LB_0LE0LB_1RF1RA_0RA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_21 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1RG_1LE1LF_1RA0LD_0LC1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1LG_1RE1RF_1LA0RD_0RC1RA_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_22 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD1RG_1LE1LA_1LF0LD_0RB1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD1LG_1RE1RA_1RF0RD_0LB1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_640_23 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD1RA_0LE---_0LF1RC_1LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0LD1LA_0RE---_0RF1LC_1RG0LG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_640_24 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LC0LD_0RA0LE_0RG1LF_1RC1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1RC0RD_0LA0RE_0LG1RF_1LC1RD_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
