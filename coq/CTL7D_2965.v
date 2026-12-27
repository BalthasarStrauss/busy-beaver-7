(* CTL7D_2965.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2965) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_00 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LC1LD_1RA1LE_1LD0LF_1LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RC1RD_1LA1RE_1RD0RF_1RG0RD_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_01 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RA1RD_1LE0RG_1LF0LE_0LC0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LA1LD_1RE0LG_1RF0RE_0RC0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_02 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_03 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RD1LA_0RE0LE_1RF0LC_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_1LD1RA_0LE0RE_1LF0RC_0RE1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_04 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1LA_0LF1RE_0RD1LC_0RB1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1RA_0RF1LE_0LD1RC_0LB1RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA0LD_1RE0LE_0RB0LG_0RD---_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA0RD_1LE0RE_0LB0RG_0LD---_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_06 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LD0LC_1RD0LE_1RA1RF_0RE---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RD0RC_1LD0RE_1LA1LF_0LE---_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_07 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_0LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_---0LA_0RA1RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_08 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RF0LD_1LE0LA_0LB0RG_1RD1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LF0RD_1RE0RA_0RB0LG_1LD1LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LB_1LE0RB_1LF1LC_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RB_1RE0LB_1RF1RC_0LA0RG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_0RF1RB_---1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_0LF1LB_---1LG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_1LF0LD_---1RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_1RF0RD_---1LA_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_12 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD1RE_0LE---_0LA0RF_1LG1RC_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD1LE_0RE---_0RA0LF_1RG1LC_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_13 : ~halts (TM_from_str "1RB0RB_1RC0RF_0LD0LG_---1RE_1RF1LG_1LC1RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_0RD0RG_---1LE_1LF1RG_1RC1LA_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_14 : ~halts (TM_from_str "1RB0RB_1RC1LB_0RD1LE_1LA1RF_---0LB_0RE1RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_0LD1RE_1RA1LF_---0RB_0LE1LG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_15 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_0LE0LD_1LA1LE_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_0RE0RD_1RA1RE_1LG0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2965_16 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RE_1RF0LE_1LD0LC_0RA0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LE_1LF0RE_1RD0RC_0LA0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_17 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1LF_1RE0LE_1RG1LA_0LD0RD_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD1RF_1LE0RE_1LG1RA_0RD0LD_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_18 : ~halts (TM_from_str "1RB0RC_0LC---_1LD0LB_0LE1LD_1RF0LF_0RG0LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD0RB_0RE1RD_1LF0RF_0LG0RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_19 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_20 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RD0LD_1RE0LF_1LB0LA_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LD0RD_1LE0RF_1RB0RA_1RG0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_21 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RE1LD_0LC1LC_1LF0RG_---0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1LE1RD_0RC1RC_1RF0LG_---0LB_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2965_22 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RF_0LE0RA_0LF1LC_1LG0LA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0LF_0RE0LA_0RF1RC_1RG0RA_1LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_23 : ~halts (TM_from_str "1RB0RC_0RC0RD_1RD0LE_0LE0RA_1LG0LF_1LC---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_1LD0RE_0RE0LA_1RG0RF_1RC---_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2965_24 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LD_0RE1LG_1LF1RD_1LA---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD0RD_0LE1RG_1RF1LD_1RA---_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
