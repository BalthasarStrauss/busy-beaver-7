(* CTL7D_1700.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1700) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_00 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD---_1LE0RB_0LF1LD_0LA0RD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD---_1RE0LB_0RF1RD_0RA0LD_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_01 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RA_1LE0LD_---0LF_1LA1LB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1RD1LA_1RE0RD_---0RF_1RA1RB_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0LE_1LB1RF_1LC0RC_0RA---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1LD0RE_1RB1LF_1RC0LC_0LA---_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_03 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD1LF_0RE0RF_1LB1RA_0LB---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD1RF_0LE0LF_1RB1LA_0RB---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LE---_0RF1RE_1LF1LA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RA_1RE---_0LF1LE_1RF1RA_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD1RE_1LD0LA_1RB1LF_1LC0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0LD1LE_1RD0RA_1LB1RF_1RC0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RF_0LD0LE_1RA0LA_1LF0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0LF_0RD0RE_1LA0RA_1RF0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_07 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD0RF_1LE1LE_0LA1LD_0RD1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1LD0LF_1RE1RE_0RA1RD_0LD1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LC0LD_1RE0RB_0LF0RD_---1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RC0RD_1LE0LB_0RF0LD_---1RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD0RB_0RE1LA_1LF0LB_1LC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD0LB_0LE1RA_1RF0RB_1RC---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_10 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0LD_0RE---_1RF1LG_1LA1RB_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0RD_0LE---_1LF1RG_1RA1LB_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0RE_1LE1RB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0LE_1RE1LB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE0LB_1RF0LD_1LD1RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_1RE0RB_1LF0RD_1RD1LA_1LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE0LF_1RF1RA_1LD0LB_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_1RE0RF_1LF1LA_1RD0RB_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RA0LD_0RE1LC_0LF0LA_1RA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LA0RD_0LE1RC_0RF0RA_1LA---_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_15 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA1LD_0LE1LC_1RF0LE_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RA1RD_0RE1RC_1LF0RE_1LA1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_16 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_0RE1LD_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1LB_0LE1RD_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_0LC1RE_0RF0LA_1LA---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1RD_0RC1LE_0LF0RA_1RA---_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1700_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_1RB0RE_0LF1LE_1RA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_1LB0LE_0RF1RE_1LA1RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE1LD_0LB1LA_1RF1RD_0RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE1RD_0RB1RA_1LF1LD_0LA0RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1RC_1LA0LC_1RA1RF_0RA---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1LC_1RA0RC_1LA1LF_0LA---_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LE1RD_0RB1LA_1RC---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RE1LD_0LB1RA_1LC---_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1LE0LF_1LA0RC_1RB1RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_1RE0RF_1RA0LC_1LB1LF_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1700_23 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_1RD0RE_1LF1RE_0RG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_1LD0LE_1RF1LE_0LG1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1700_24 : ~halts (TM_from_str "1RB0LG_1LC1LE_0RA0LD_1LA---_1LF1RF_1LB0RG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0LA0RD_1RA---_1RF1LF_1RB0LG_0RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
