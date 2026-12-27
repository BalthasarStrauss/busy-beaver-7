(* CTL7D_5326.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5326) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LE_1LB1RB_1LC1LF_1RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RE_1RB1LB_1RC1RF_1LG0RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0RB1RE_---1LF_1LC0LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_0LB1LE_---1RF_1RC0RF_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5326_02 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LC0LB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RC0RB_------") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_03 : ~halts (TM_from_str "1RB0LA_1LC---_1RD1RC_0RE0RD_1LF1LG_0LE1LE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1LD1LC_0LE0LD_1RF1RG_0RE1RE_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5326_04 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LB1LD_0RB0RF_1RF1LA_1RG---_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RB1RD_0LB0LF_1LF1RA_1LG---_0RD1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_05 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_0LD1LA_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_0RD1RA_------") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5326_06 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD1RF_0RB1LE_0LD1LC_---1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0RD1LF_0LB1RE_0RD1RC_---1LG_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_07 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LC1LD_1LE0LD_1RF---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0RC1RD_1RE0RD_1LF---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_08 : ~halts (TM_from_str "1RB0LB_1LA0RC_0LC1LD_1LE0LD_1RF---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_0RC1RD_1RE0RD_1LF---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_09 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LA0RD_0RG1RE_1RF1RC_1LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RA0LD_0LG1LE_1LF1LC_1RD1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_10 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1LE1RB_0RE1RF_1LF1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1RE1LB_0LE1LF_1RF1RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RG_1LD1LA_---0RF_1RA0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LG_1RD1RA_---0LF_1LA0RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5326_13 : ~halts (TM_from_str "1RB0LC_0RC1LB_1LD1RF_1LE1LG_1RC1LA_0RC1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RB_1RD1LF_1RE1RG_1LC1RA_0LC1LC_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LD1LB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF1LB_0RD1RB_------") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5326_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LB1RE_0RD1LF_0RG0LD_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_1RB1LE_0LD1RF_0LG0RD_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_16 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5326_17 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1LD_1LC0LG_0RF0LA_0RA0RG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LE1RD_1RC0RG_0LF0RA_0LA0LG_0RF0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5326_18 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RB_0RA0LE_1RA1LF_1LA---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LB_0LA0RE_1LA1RF_1RA---_------") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_19 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA0RD_1RE0LA_0RG0RF_0RB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA0LD_1LE0RA_0LG0LF_0LB0LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_20 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1LE0LA_1LF1LD_0RB---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1RE0RA_1RF1RD_0LB---_1RF1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_21 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LC_1RE0LC_0RF---_0RA1RF_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RC_1LE0RC_0LF---_0LA1LF_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LD_1RF1LE_0LC1RC_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RD_1LF1RE_0RC1LC_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_23 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD1RF_1LE1LE_1LA1LE_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1LD1LF_1RE1RE_1RA1RE_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5326_24 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LD_1LE1LB_0RD1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RD_1RE1RB_0LD1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
