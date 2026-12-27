(* CTL7D_5254.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5254) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_00 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0LC_0RA1LE_---1LF_1LB0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD0RC_0LA1RE_---1RF_1RB0LG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA0RA_1LE1RF_0LB1RA_0RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA0LA_1RE1LF_0RB1LA_0LG0RC_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RE1LD_1LB1LG_0RB1RA_0RC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0LE1RD_1RB1RG_0LB1LA_0LC0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LA0RA_1LE0RF_0LD0LB_0RG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RA0LA_1RE0LF_0RD0RB_0LG1RE_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5254_04 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LB0RF_0LE0LB_0LC0RG_0RE---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RB0LF_0RE0RB_0RC0LG_0LE---_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5254_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0LG_1LE0LB_0LA1RF_1RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0RG_1RE0RB_0RA1LF_1LG---_1LE0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_06 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD---_1LF1LE_1RA0LB_1RG0LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD---_1RF1RE_1LA0RB_1LG0RD_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_07 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0RD_0LB1RA_1RF0RC_1LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LE0LD_0RB1LA_1LF0LC_1RB0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_08 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LD1RG_1LE---_1RA1LC_1RG1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RD1LG_1RE---_1LA1RC_1LG1RA_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5254_09 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_1RE0RF_1LC1LE_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1LD0RE_1LE0LF_1RC1RE_0LA1LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_---1LE_1LD1LF_1LA0LG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_---1RE_1RD1RF_1RA0RG_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0RA_0RE0RG_1LA1LC_0LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD0LA_0LE0LG_1RA1RC_0RA1RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5254_12 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1RG_---0LE_1LF0LE_0RA0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1LG_---0RE_1RF0RE_0LA0RC_1LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB0RC_1RE1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB0LC_1LE1LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_14 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RD_1LE0LG_0LF1RF_1RA0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LD_1RE0RG_0RF1LF_1LA0RB_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_15 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RD_1LE1LG_0LF1RF_1RA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LD_1RE1RG_0RF1LF_1LA0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_16 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1RD_0RG0LE_---0LC_0RD0LA_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1LD_0LG0RE_---0RC_0LD0RA_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_17 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LA0LD_0RE0LE_1RF0LB_0RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_1RA0RD_0LE0RE_1LF0RB_0LB1LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5254_18 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD1RG_1LE1RD_1RA1LF_1LD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1LD1LG_1RE1LD_1LA1RF_1RD0RE_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5254_19 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF1RA_0RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF1LA_0LB0RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_20 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RA_1LE1LA_0RC0LB_1RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LA_1RE1RA_0LC0RB_1LG0LE_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_21 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0LD_1RE0LB_1RA1RB_0RD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0RD_1LE0RB_1LA1LB_0LD0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_22 : ~halts (TM_from_str "1RB1LD_1LC0RG_---0RD_0RF0LE_1LF1LG_1RG1LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---0LD_0LF0RE_1RF1RG_1LG1RF_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_23 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LE0RA_0RE---_0RF0LB_1RC1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_1RE0LA_0LE---_0LF0RB_1LC1LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5254_24 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA---_1RF1LE_0LD1RB_0RA0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA---_1LF1RE_0RD1LB_0LA0LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
