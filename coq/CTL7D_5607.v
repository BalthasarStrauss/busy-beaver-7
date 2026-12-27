(* CTL7D_5607.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5607) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RC1LE_0RC0LF_1LE0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1LC1RE_0LC0RF_1RE0RC_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RA_1LE0RB_0LF0RB_0LG0LE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LA_1RE0LB_0RF0LB_0RG0RE_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_02 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE1LD_0LF0RG_0LA0LD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE1RD_0RF0LG_0RA0RD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RB_1LE0LD_1LB0LF_0RF0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LB_1RE0RD_1RB0RF_0LF0RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LF0LE_1LD0LD_1LG1LB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RF0RE_1RD0RD_1RG1RB_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_05 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RC_1LE1RD_0LG0LF_0LE0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LC_1RE1LD_0RG0RF_0RE0LA_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_06 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RG_1LE1RC_0RD0LF_0LD0LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LG_1RE1LC_0LD0RF_0RD0RE_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_07 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RB_0LE1RA_0LF0LC_0RG1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LB_0RE1LA_0RF0RC_0LG1RF_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_08 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LC_0RF0LE_1RG1RF_0RE0RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD0RC_0LF0RE_1LG1LF_0LE0LA_1RC1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LA1LE_1LF1LD_1LG0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RA1RE_1RF1RD_1RG0LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_10 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD1LA_0RE1LE_1LF0RB_1LD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0LC_1LD1RA_0LE1RE_1RF0LB_1RD1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5607_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC1RF_0RB1LF_1RD0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LE_1RC1LF_0LB1RF_1LD0RA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0RA_1LE1RC_0LF0LE_0RG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0LA_1RE1LC_0RF0RE_0LG1RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_13 : ~halts (TM_from_str "1RB0LA_1LB1RC_1RE1LD_1LE0LC_1RF0RE_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_1LE1RD_1RE0RC_1LF0LE_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_14 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RC0RD_1LE0RB_1LF1LG_0RA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LC0LD_1RE0LB_1RF1RG_0LA1RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_15 : ~halts (TM_from_str "1RB0LB_0RC0RB_0RD0LG_1RE1LF_1LA---_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0LD0RG_1LE1RF_1RA---_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_16 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0LE_1LD1LB_0RA1LA_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD0RE_1RD1RB_0LA1RA_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_17 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LF1LD_1RE---_1LA0RB_1LE0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RF1RD_1LE---_1RA0LB_1RE0RG_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_18 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LF1LA_0RB0RE_1RA---_0LG0RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RF1RA_0LB0LE_1LA---_0RG0LG_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5607_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LC_1LE0RF_1RA0RA_1RG---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LD0RC_1RE0LF_1LA0LA_1LG---_0LD0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_20 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0LG_1LE0RD_0RF1LA_1LC0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0RG_1RE0LD_0LF1RA_1RC0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_21 : ~halts (TM_from_str "1RB0LC_0LC1LC_---0RD_1LE1RD_1LA1LF_1LG0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_---0LD_1RE1LD_1RA1RF_1RG0RE_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_22 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1LA_1RE0LB_1LC1LF_---0RG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1RA_1LE0RB_1RC1RF_---0LG_1LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_23 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE1RG_0RB0LF_1LA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE1LG_0LB0RF_1RA1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5607_24 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RC0LF_1LA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RG_0LC0RF_1RA---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
