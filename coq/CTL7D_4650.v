(* CTL7D_4650.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4650) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE0LD_1LA1LE_1RF1LC_1RF0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE0RD_1RA1RE_1LF1RC_1LF0LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB1LD_0LE0LC_1RF1LA_1RB1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB1RD_0RE0RC_1LF1RA_1LB1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD0RB_1LE0RF_1LF0LE_0LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD0LB_1RE0LF_1RF0RE_0RA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0LA1LF_0LG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RB1LC_0RA1RF_0RG1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0LE1RC_0LA1LC_0LG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_0RE1LC_0RA1RC_0RG1RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4650_05 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1RC_1LE1LG_0RC0LF_0LG0LE_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1LC_1RE1RG_0LC0RF_0RG0RE_0LD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_06 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1LB0LE_1LG1LD_1LB0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1RB0RE_1RG1RD_1RB0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_07 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0LE1LF_0RB1LE_0RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0RE1RF_0LB1RE_0LC1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD1LD_1LE0LC_1RF0RB_---1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD1RD_1RE0RC_1LF0LB_---1LG_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4650_09 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LC_1RE1RA_1LF1RD_1LE1LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RC_1LE1LA_1RF1LD_1RE1RG_1RC1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_10 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LC_1RA1LE_1RF0LC_1RG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1RC_1LA1RE_1LF0RC_1LG1RF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_11 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_0RA0LF_1LF1RA_1LG1LE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_0LA0RF_1RF1LA_1RG1RE_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_12 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA1LE_1RF0LC_1RG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA1RE_1LF0RC_1LG1RF_0RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_13 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LG0LD_0RE1LA_1RA1RE_1RB1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RG0RD_0LE1RA_1LA1LE_1LB1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_1RF1RA_1LA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_1LF1LA_1RA0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_15 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0RG0RB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_16 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE0LD_1RE0RB_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1LE0RD_1LE0LB_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_17 : ~halts (TM_from_str "1RB0RF_0RC---_0LC1RD_1RE0LC_1RF0RG_1LD0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RC1LD_1LE0RC_1LF0LG_1RD0LE_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_18 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_19 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD1RG_1LE0LB_1RF1LD_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1LD1LG_1RE0RB_1LF1RD_0LD1LA_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC0LG_1RB0LC_1LB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_1RC0RG_1LB0RC_1RB1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_1RB1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_1LB1LD_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_22 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LE_0LA1LD_1LC1RF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1RE_0RA1RD_1RC1LF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_23 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_1LE0LD_1LF0LE_1RA1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_1RE0RD_1RF0RE_1LA1RF_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4650_24 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LA0LD_0LE1LF_0RB1LE_---1LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RA0RD_0RE1RF_0LB1RE_---1RG_1LE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
