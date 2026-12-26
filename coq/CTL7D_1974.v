(* CTL7D_1974.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1974) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_00 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0LE_0RB1LF_0LA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_0RE0RE_0LB1RF_0RA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_01 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0RG_0RB1LF_0LA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_0RE0LG_0LB1RF_0RA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE1RF_0RB1LF_0LA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_0RE1LF_0LB1RF_0RA0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_03 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE1RG_0RB1LF_0LA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_0RE1LG_0LB1RF_0RA0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_1LE0LE_1RB0LD_1RB0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_1RE0RE_1LB0RD_1LB0RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD---_1LE0LF_0LF1LD_1RA0RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD---_1RE0RF_0RF1RD_1LA0LG_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1974_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1974_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1974_08 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB1RE_1LC1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB1LE_1RC1LA_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1974_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB1RE_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB1LE_1RC1LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1974_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LE_1LC0LB_1LC0LG_1RA1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RE_1RC0RB_1RC0RG_1LA1RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_11 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LE_1LE---_0LF1LB_1RG1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RE_1RE---_0RF1RB_1LG1RF_1LA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_12 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LE_1RE---_0LF1LB_1RG1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RE_1LE---_0RF1RB_1LG1RF_1LA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_13 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LF_1LE0RF_0LF0LE_0RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RF_1RE0LF_0RF0RE_0LA0RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_14 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1RC_1LE0RF_0LF0LE_0RA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1LC_1RE0LF_0RF0RE_0LA0RD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_15 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1RC_1LE0RF_0LF0LE_0RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1LC_1RE0LF_0RF0RE_0LA0RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_16 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1RG_1LE0RF_0LF0LE_0RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1LG_1RE0LF_0RF0RE_0LA0RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1974_17 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD1RE_1LE---_1LF0RG_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_0LD1LE_1RE---_1RF0LG_0RG0RF_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_18 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LE_0LE0RE_1RF0LC_0RA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RE_0RE0LE_1LF0RC_0LA1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_19 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LF_0LE0RF_1RG0LF_1RC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RF_0RE0LF_1LG0RF_1LC0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_20 : ~halts (TM_from_str "1RB1RG_0RC0RG_1RD0LC_1RE---_1LF1LE_1LA0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1LD0RC_1LE---_1RF1RE_1RA0RE_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_21 : ~halts (TM_from_str "1RB1RG_0RC1LA_1LD1RA_1LE1LA_1RF0LD_---1LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_1RD1LA_1RE1RA_1LF0RD_---1RC_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_22 : ~halts (TM_from_str "1RB1RG_0RC1LA_1LD1RB_0LE0LD_0RF0LC_1RF0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_1RD1LB_0RE0RD_0LF0RC_1LF0LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_23 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD0LC_1LE0LB_1RA0LF_1LC0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD0RC_1RE0RB_1LA0RF_1RC0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1974_24 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD0LC_1LE0LC_1RA0LF_1LC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD0RC_1RE0RC_1LA0RF_1RC0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
