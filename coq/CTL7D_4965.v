(* CTL7D_4965.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4965) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4965_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RD0LB_0LE1LD_0RF1RG_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0LD0RB_0RE1RD_0LF1LG_0LA0RD_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_---0LD_1RE1RB_1RF1LA_0RA0LE_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_---0RD_1LE1LB_1LF1RA_0LA0RE_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_02 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0LB_0RE0RC_1RA0LC_0RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD0RB_0LE0LC_1LA0RC_0LA1LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_03 : ~halts (TM_from_str "1RB0LG_1LC1LG_1LF1LD_1RE0LC_---1RD_0RA1LF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1RF1RD_1LE0RC_---1LD_0LA1RF_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF1LD_1RE0LC_1RG1RB_0RF1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RF1RD_1LE0RC_1LG1LB_0LF1LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD1LD_0LE0LC_0RF1RB_1RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD1RD_0RE0RC_0LF1LB_1LG1LB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_06 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RB1LD_0RE1LF_1LF1RE_---1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LB1RD_0LE1RF_1RF1LE_---1RA_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1LC_1RE1RF_0RB1RE_---1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1RC_1LE1LF_0LB1LE_---1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4965_08 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_0RE0RB_0LE1LF_1RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LA_0LE0LB_0RE1RF_1LC0RG_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_09 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1RE0LB_0RF1RF_1LG0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LA_1LE0RB_0LF1LF_1RG0LC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_10 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD---_1RE1LE_0LF0RG_1LA1RF_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD---_1LE1RE_0RF0LG_1RA1LF_1LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_11 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD---_1RE0LE_0RF0RA_1LF0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD---_1LE0RE_0LF0LA_1RF0RB_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_12 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0LD_0LE0RB_1LA1LF_0LB1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0RD_0RE0LB_1RA1RF_0RB1RD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_13 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD0RB_1RB0RE_1LC---_1RA1LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD0LB_1LB0LE_1RC---_1LA1RF_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_14 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD1RA_0RA0LE_---1LF_0LG1LE_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD1LA_0LA0RE_---1RF_0RG1RE_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1LE0RE_0LF---_0RG0LC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1RE0LE_0RF---_0LG0RC_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_1LE0LD_0RE0LF_1LA0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LB_1RE0RD_0LE0RF_1RA0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_17 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1LE0LD_1LA0LE_1RB1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1RE0RD_1RA0RE_1LB1LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_18 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_19 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD---_1LE1LD_0LF0LE_1RF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1LD---_1RE1RD_0RF0RE_1LF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD1RF_1LE1LE_0LA0LC_1LD0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD1LF_1RE1RE_0RA0RC_1RD0LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD1RF_1RA1LE_0LA0LC_1LE0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD1LF_1LA1RE_0RA0RC_1RE0LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4965_22 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD0RA_1LB1RD_1LB0LF_---1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD0LA_1RB1LD_1RB0RF_---1RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4965_23 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD---_0RE1RD_1LF0RA_1LA0LB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD---_0LE1LD_1RF0LA_1RA0RB_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4965_24 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD---_0RE1LG_1LF0RA_1LA0LB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD---_0LE1RG_1RF0LA_1RA0RB_1RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
