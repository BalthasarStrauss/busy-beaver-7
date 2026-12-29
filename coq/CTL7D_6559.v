(* CTL7D_6559.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6559) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_00 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RF_0RE1LG_---1LF_1LA0RB_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LF_0LE1RG_---1RF_1RA0LB_0RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_01 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LF1LD_1RE---_0RE1RB_0LG1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_0RF1RD_1LE---_0LE1LB_0RG1RA_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_02 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1RA_0LE0RE_0RG0LB_1LA---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD1LA_0RE0LE_0LG0RB_1RA---_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_03 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RA_1RE0LG_1RF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LA_1LE0RG_1LF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_04 : ~halts (TM_from_str "1RB0LB_1LA0RC_0LD---_1LE0LD_0RA0RF_1RG1RF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_0RD---_1RE0RD_0LA0LF_1LG1LF_0LD0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6559_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LE0RD_---0RB_0LF0LA_1LA0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1RE0LD_---0LB_0RF0RA_1RA0RA_1LB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LG_1RE---_1RF0RE_1RC0RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA0RG_1LE---_1LF0LE_1LC0LA_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_1RE0LF_1RC0RE_1LC1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD0LA_1LE0RF_1LC0LE_1RC1LC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LF_0RE0LB_1RF1RD_1LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RF_0LE0RB_1LF1LD_1RG1RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6559_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RE_1LE1LF_0RC0RA_1LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LE_1RE1RF_0LC0LA_1RG---_1LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6559_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LB_1LE---_1RF0LF_1RG0RE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RB_1RE---_1LF0RF_1LG0LE_0LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LG_1RE---_0RF1RC_0LA1LA_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RG_1LE---_0LF1LC_0RA1RA_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RG1LD_1RE1RA_0LB0LF_---1LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LG1RD_1LE1LA_0RB0RF_---1RA_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RB0RD_0LD0LE_1LF1LA_1RE---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LB0LD_0RD0RE_1RF1RA_1LE---_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD1RF_1LE0RF_---0LA_1LA0RG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1LD1LF_1RE0LF_---0RA_1RA0LG_0LC1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RG_1LA0RE_1LC1RA_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD0LG_1RA0LE_1RC1LA_1LA0LE_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6559_16 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0RF_1LA0LC_0LA1RG_1RE1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0LF_1RA0RC_0RA1LG_1LE1LD_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RE_0LE0RE_0RA1LF_0LD---_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LE_0RE0LE_0LA1RF_0RD---_0LC0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_18 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_19 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_20 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RF1LA_1LE1LG_0LB---_0RG0RF_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_1LF1RA_1RE1RG_0RB---_0LG0LF_1RG1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_1LE1LD_1RF1LA_---0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LG_1RE1RD_1LF1RA_---0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6559_22 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_---1LE_1LB0LB_1RA0RG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LF_---1RE_1RB0RB_1LA0LG_1LE1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6559_23 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0RG_1RD0LB_0LF0LE_1LG---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0LG_1LD0RB_0RF0RE_1RG---_0LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6559_24 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1RC_1LE0RF_0LF1LC_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1LC_1RE0LF_0RF1RC_0LA1RG_0RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
