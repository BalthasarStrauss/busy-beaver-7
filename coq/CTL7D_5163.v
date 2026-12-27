(* CTL7D_5163.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5163) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LE_0LE0LD_1RF1RB_1LF0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RE_0RE0RD_1LF1LB_1RF0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_01 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RF1LD_1LE1LA_0RA0LG_0RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LF1RD_1RE1RA_0LA0RG_0LB1LE_---1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_02 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LA1LB_0LA0RE_---1RF_1RB1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1RA1RB_0RA0LE_---1LF_1LB1LG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5163_03 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD0RC_1RE0RA_1LB1LF_0LG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_0LD0LC_1LE0LA_1RB1RF_0RG1RG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_04 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RD_1LA0LE_1RF0LF_0LG---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LD_1RA0RE_1LF0RF_0RG---_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_1LA1LD_0RB0RA_1LG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_1RA1RD_0LB0LA_1RG0RE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RD_1LA1LA_---1RF_0RG1RB_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1LD_1RA1RA_---1LF_0LG1LB_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5163_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RD_1LA0LE_1RF0RF_1RG---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD1LD_1RA0RE_1LF0LF_1LG---_0LC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0LF1LE_1RF0RA_1RB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LG_0RF1RE_1LF0LA_1LB0RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_09 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD0RF_1LE---_1LF1LA_1RG0LE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1LD0LF_1RE---_1RF1RA_1LG0RE_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_10 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0RB_1LA0LD_---0RF_1RB1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD0LB_1RA0RD_---0LF_1LB1LG_0LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_11 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1RG_---0LE_0LF1LE_1LG0LA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1LG_---0RE_0RF1RE_1RG0RA_0LB0LF") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LD_1RF1LE_0LC1LE_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RD_1LF1RE_0RC1RE_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1LC_0LC1LE_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1RC_0RC1RE_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1LC_0LC1LE_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1RC_0RC1RE_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1RC_---0LD_1LA0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1LC_---0RD_1RA0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LE_0LC1LD_1RF1RD_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RE_0RC1RD_1LF1LD_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_17 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RB1RD_1RE0LE_1LF1LG_---1LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_1LB1LD_1LE0RE_1RF1RG_---1RA_0RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5163_18 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RE1LD_1LC1LB_0RA1RF_0LD1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_1LE1RD_1RC1RB_0LA1LF_0RD1LE_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_19 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD---_1LE0LB_1RF0RA_1LA0RG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD---_1RE0RB_1LF0LA_1RA0LG_0RE0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_20 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RF_1LE1RA_0LA0RA_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LF_1RE1LA_0RA0LA_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_21 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0RA_1LA0LF_0LB0LB_1RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0LA_1RA0RF_0RB0RB_1LG1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_22 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RA_1LE1LA_1RA1LE_0RC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LA_1RE1RA_1LA1RE_0LC0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5163_23 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_1LE---_1LF0LF_0RC0LA_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_1RE---_1RF0RF_0LC0RA_0LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5163_24 : ~halts (TM_from_str "1RB0LD_1LC0LC_0RA1LB_1RE0LA_1RF0RC_1RG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_0LA1RB_1LE0RA_1LF0LC_1LG0RE_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
