(* CTL7D_1965.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1965) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_00 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---1RB_1LG1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---1LB_1RG1LA_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_01 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LE0RD_0RB1RA_1LF1RE_0RB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RE0LD_0LB1LA_1RF1LE_0LB0RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_02 : ~halts (TM_from_str "1RB1RG_0LC0RE_0LD1LC_1LA0RF_1RF1RA_1LC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_0RD1RC_1RA0LF_1LF1LA_1RC1RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_03 : ~halts (TM_from_str "1RB1RG_0LC0RE_0LE1LD_1LE0LE_1RF0LD_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_0RE1RD_1RE0RE_1LF0RD_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1965_04 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_1LB0RF_1RE1LD_1RD1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1RA0RD_1RB0LF_1LE1RD_1LD1LC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA0LD_1LB0LA_0RF1LE_1RC0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA0RD_1RB0RA_0LF1RE_1LC0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1965_06 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RF1RD_1LE---_0LC0LE_0RA0RB_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LF1LD_1RE---_0RC0RE_0LA0LB_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_---1LD_1LE0LD_0LF1LE_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_---1RD_1RE0RD_0RF1RE_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_---1LD_1LE0LD_0LF1LG_1RA0LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_---1RD_1RE0RD_0RF1RG_1LA0RF_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LD1LB_1LE0LA_1RB0LE_1RA0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0RD1RB_1RE0RA_1LB0RE_1LA0LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_10 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1LD_1LE1LA_0LC1LE_---1RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0LA1RD_1RE1RA_0RC1RE_---1LC_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_11 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RD1LC_1RA0LE_1LA1LE_1RD0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0LD1RC_1LA0RE_1RA1RE_1LD0RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_12 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LE0RD_0RB0LD_1LD1RE_0RB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RE0LD_0LB0RD_1RD1LE_0LB1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_13 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LE1LD_1LC0LB_1RB1RA_1LD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RE1RD_1RC0RB_1LB1LA_1RD1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_14 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA0RD_0LE1LE_1LF1LD_1LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA0LD_0RE1RE_1RF1RD_1RC0RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_15 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA0RD_0LE1LE_1LF1LD_1LC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA0LD_0RE1RE_1RF1RD_1RC0LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1965_16 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RE1LD_1LE0LB_1RD1LC_0RA---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1LE1RD_1RE0RB_1LD1RC_0LA---_1LD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_17 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE1LD_1LC---_1LF0LB_1LA0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RE1RD_1RC---_1RF0RB_1RA0RE_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_18 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LF1LD_0LE1RA_1RC0LC_---1LE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RF1RD_0RE1LA_1LC0RC_---1RE_0LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_19 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LG1LD_0LE---_0LF0RA_0RB1LC_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RG1RD_0RE---_0RF0LA_0LB1RC_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_20 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LG1LD_0LE---_0LF0RA_1LG1LC_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RG1RD_0RE---_0RF0LA_1RG1RC_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_21 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RD1LC_0LC0LE_---1LF_1RB1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1LD1RC_0RC0RE_---1RF_1LB1RG_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_22 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RE0LD_0LE1LD_0RF1RB_1RA---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1LE0RD_0RE1RD_0LF1LB_1LA---_1LC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_23 : ~halts (TM_from_str "1RB1RG_0LC1LA_1LD1LB_1RE0LF_1RA0RF_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_1RD1RB_1LE0RF_1LA0LF_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1965_24 : ~halts (TM_from_str "1RB1RG_0LC1LA_1LD1LB_1RE1RE_1RA0RF_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_1RD1RB_1LE1LE_1LA0LF_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
