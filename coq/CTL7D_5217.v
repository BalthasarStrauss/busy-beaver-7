(* CTL7D_5217.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5217) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_00 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RB0LD_0LE0LC_0RF1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_1LB0RD_0RE0RC_0LF1RG_0LA1LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RB0LD_0LE0LC_0RF1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LB0RD_0RE0RC_0LF1RG_0LA1LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_02 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RE_1LB0LD_0RE1RD_1LG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LE_1RB0RD_0LE1LD_1RG---_0LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_03 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1RC_1LE1RE_1LB1LF_1LE0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD1LC_1RE1LE_1RB1RF_1RE0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_0LB1RE_1RB1LF_0LG1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD---_0RB1LE_1LB1RF_0RG1RA_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_05 : ~halts (TM_from_str "1RB0LG_0LC---_1RG0LD_1RE0LC_1LF0LF_0RD1LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LG0RD_1LE0RC_1RF0RF_0LD1RE_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_06 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA1LD_1LE0RB_0LF1LE_1LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RA1RD_1RE0LB_0RF1RE_1RC0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD---_1LD0LE_1LF0LA_1RB1RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD---_1RD0RE_1RF0RA_1LB1LD_1LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE1LG_0RC1LD_---1RA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE1RG_0LC1RD_---1LA_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD0LC_1RE0LA_0RF1RC_0RB1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD0RC_1LE0RA_0LF1LC_0LB1LF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE1LD_1RC0LE_0LD1LA_1RB0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE1RD_1LC0RE_0RD1RA_1LB0LF_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_11 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LD_1LE0RE_1LF0LB_0LA1RA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1RD_1RE0LE_1RF0RB_0RA1LA_1RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_12 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0LF_0RB0LE_1LA0RB_1LC1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0RF_0LB0RE_1RA0LB_1RC1LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5217_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LD_0LF0RE_0RA1LC_1LA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0RD_0RF0LE_0LA1RC_1RA0RC_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_0LA0LE_0LF0RE_1LD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_0RA0RE_0RF0LE_1RD0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LF0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RF0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_0LA0LE_0LA0RF_0LC---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_0RA0RE_0RA0LF_0RC---_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_0LA0LE_0LF0RF_0LC0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_0RA0RE_0RF0LF_0RC0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_18 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RG_0LE1LD_0LF1LD_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LG_0RE1RD_0RF1RD_1LA1LB_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_19 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RG_0LE1LD_0LF1RC_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LG_0RE1RD_0RF1LC_1LA1LB_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_20 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1RG_1RE---_1LB0RC_1LA0LC_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1LG_1LE---_1RB0LC_1RA0RC_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_21 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RB_---1LE_1RC0LF_1RG1LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LB_---1RE_1LC0RF_1LG1RC_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_22 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_---1LE_0LG1RF_0RB1RG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_---1RE_0RG1LF_0LB1LG_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5217_23 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RF_1LB0LC_1LD1LG_0LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LF_1RB0RC_1RD1RG_0RA1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5217_24 : ~halts (TM_from_str "1RB0RA_1LC---_1RD1RC_0LE0RG_0LA1LF_1LE0LE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC---_1LD1LC_0RE0LG_0RA1RF_1RE0RE_0RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
