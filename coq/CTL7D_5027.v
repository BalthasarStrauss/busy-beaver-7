(* CTL7D_5027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5027) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_00 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LC0RE_1RB1RF_1RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0RD_0RC0LE_1LB1LF_1LG---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_01 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RB_---1LA_0LF1LC_1LB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LB_---1RA_0RF1RC_1RB1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_02 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RB_---1LA_0LF1LC_1LB1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LB_---1RA_0RF1RC_1RB1LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RG_---0LE_1RG1LF_1LG1LC_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0LG_---0RE_1LG1RF_1RG1RC_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_04 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1RA_1LE0LD_1RA1LF_0LG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1LA_1RE0RD_1LA1RF_0RG0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5027_05 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LG_1LB1LF_1LC1LE_1RB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RG_1RB1RF_1RC1RE_1LB1LF_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5027_06 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1LE0LB_1LF0LE_1RB0LG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD---_1RE0RB_1RF0RE_1LB0RG_1LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5027_07 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RB_1LE1RB_1LF0LE_1LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD1LB_1RE1LB_1RF0RE_1RG0RC_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_08 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_---1LE_1LA0LG_0RD1RB_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_---1RE_1RA0RG_0LD1LB_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_09 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_1RB1LE_1LA0LD_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_1LB1RE_1RA0RD_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_10 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_1RG1LE_1LA0LA_0RD1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_1LG1RE_1RA0RA_0LD1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_11 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE0LD_1LC0LE_1LD0RF_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE0RD_1RC0RE_1RD0LF_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_12 : ~halts (TM_from_str "1RB0RC_0LC0RD_---1LD_1LE1RD_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_---1RD_1RE1LD_1LA0LF_1RG1LF_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_13 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RA0LD_1LC0LE_1LD1RG_0RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LA0RD_1RC0RE_1RD1LG_0LE0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_14 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RF1RD_1LE1RA_0LB1LE_1LG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LF1LD_1RE1LA_0RB1RE_1RG---_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_15 : ~halts (TM_from_str "1RB0RC_0LC1RB_0LD1LC_1RE0LE_1RF0LG_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_0RD1RC_1LE0RE_1LF0RG_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_16 : ~halts (TM_from_str "1RB0RC_0LC1RB_0LD1LC_1RE0LE_1RF0LG_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_0RD1RC_1LE0RE_1LF0RG_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_17 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA0LD_1LC0RE_1LB---_0RG1RC_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA0RD_1RC0LE_1RB---_0LG1LC_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_18 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LD1LC_0RE1LG_0LG1RF_---0RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1RD1RC_0LE1RG_0RG1LF_---0LA_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_19 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RA_1LE1LG_0LF0LD_1RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RD1LA_1RE1RG_0RF0RD_1LB1LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_20 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RA_0LE1LC_1RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LA_0RE1RC_1LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_21 : ~halts (TM_from_str "1RB0RC_1LA---_1LE1RD_1LD1RA_0LF0LE_1RG0LC_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE1LD_1RD1LA_0RF0RE_1LG0RC_1LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_22 : ~halts (TM_from_str "1RB0RC_1LA1RB_1LD1RC_0LG1LE_1RF0LD_---1RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LB_1RD1LC_0RG1RE_1LF0RD_---1LE_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_23 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1LG_0RE---_1LF1RE_0LG1LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1RG_0LE---_1RF1LE_0RG1RC_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5027_24 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD0RF_0LE---_0LG0LF_1LA1LE_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_1RD0LF_0RE---_0RG0RF_1RA1RE_0LG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
