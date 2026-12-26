(* CTL7D_1694.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1694) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_00 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1RD_1LA1RG_0RB0LA_1RD0RB_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LF1LD_1RA1LG_0LB0RA_1LD0LB_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_01 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1RA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1LA1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD1LD_1LC1RE_1LG1LA_1RB1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LD1RD_1RC1LE_1RG1RA_1LB1LD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_---0RD_1LE1RD_1LF1LG_1LA0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_---0LD_1RE1LD_1RF1RG_1RA0RC_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1694_04 : ~halts (TM_from_str "1RB0LE_0LC1RA_---1LD_1LE1LB_1LF1RG_1RA1LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_---1RD_1RE1RB_1RF1LG_1LA1RA_0LA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE0RD_0RB0RF_1LA0LC_0LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LE0LD_0LB0LF_1RA0RC_0RB0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1694_06 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RF_1LA1LC_1LF1LG_0LA1LF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LF_1RA1RC_1RF1RG_0RA1RF_1LF1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_07 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RG_1LA---_0RF0LF_1LG0RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LG_1RA---_0LF0RF_1RG0LD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_08 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD0LA_1LE1RA_1LF0LC_1LB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD0RA_1RE1LA_1RF0RC_1RB1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RD_1LE1RG_1RB0LF_1LE0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LD_1RE1LG_1LB0RF_1RE0RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1694_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RD_0LE1RG_1LF1LA_1LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LD_0RE1LG_1RF1RA_1RA0RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1LE0LA_1LF0LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD1RA_1RE0RA_1RF0RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1RC0LC_1LF0LG_0LA1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1LC0RC_1RF0RG_0RA1RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RB_1LA0LA_1RC0LF_1RB0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LB_1RA0RA_1LC0RF_1LB0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LG_1LA0LA_0LD1LC_0RA1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RG_1RA0RA_0RD1RC_0LA1LB_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_15 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LE_1LA0LG_1LC0RA_1RE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RE_1RA0RG_1RC0LA_1LE1RA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RA_1LE---_0LF1LE_1RA0LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LA_1RE---_0RF1RE_1LA0RG_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_17 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_1RE1LA_0LF1LE_0RA1LD_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD---_1LE1RA_0RF1RE_0LA1RD_0LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_18 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RE_0LA1LD_1RF0LG_1LD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LE_0RA1RD_1LF0RG_1RD0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_19 : ~halts (TM_from_str "1RB0LE_0RC1LC_0RD0LA_1LD0LA_1LG0LF_1LB1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_0LD0RA_1RD0RA_1RG0RF_1RB1RB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_20 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RB_0LE1LF_1RC1LC_0LA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LB_0RE1RF_1LC1RC_0RA0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_21 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD---_1LE0RB_0LF1LD_0LA0RD_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD---_1RE0LB_0RF1RD_0RA0LD_0LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_22 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RA_1LE1RA_---1LF_0LG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LA_1RE1LA_---1RF_0RG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1694_23 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LE_0LE---_1LF0RG_1LA0LF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RE_0RE---_1RF0LG_1RA0RF_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1694_24 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LA1RF_1LA0LE_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LA_1RA1LF_1RA0RE_0LE1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
