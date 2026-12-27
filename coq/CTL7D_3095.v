(* CTL7D_3095.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3095) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RG0LD_0RE0LC_1LF0LB_0RE---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LG0RD_0LE0RC_1RF0RB_0LE---_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_01 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LE0LD_1LC0RE_1RF0LG_0LA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RE0RD_1RC0LE_1LF0RG_0RA0LD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_02 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_1RB---_0LF0RA_1LB0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RB_1LB---_0RF0LA_1RB0RG_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_03 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LD0LD_1LE1LG_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0RD0RD_1RE1RG_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3095_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_---1LD_1LE1LF_1RC1RG_1LA0LD_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_---1RD_1RE1RF_1LC1LG_1RA0RD_0LE1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_05 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD0LD_1LA0LC_0LE0RF_1RG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD0RD_1RA0RC_0RE0LF_1LG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_06 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LE1LD_1LC0LF_0RA0LC_---1LE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RE1RD_1RC0RF_0LA0RC_---1RE_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3095_07 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_1LC1LE_0LA1LF_0RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_1RC1RE_0RA1RF_0LG0RD_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_08 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RG_1RA0RE_1RD0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LG_1LA0LE_1LD0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_09 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RG_1LC1LF_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LG_1RC1RF_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_10 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RG_1LF1LF_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LG_1RF1RF_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_11 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0LC_0LE1RE_0RF0RA_1RG---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0RC_0RE1LE_0LF0LA_1LG---_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_12 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LE_1LA0LC_1RF0RD_0RG1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RE_1RA0RC_1LF0LD_0LG1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3095_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD1LE_0LE---_1LF0LG_1RG0LC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD1RE_0RE---_1RF0RG_1LG0RC_0RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_14 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_15 : ~halts (TM_from_str "1RB1RB_0LB1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RB1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_16 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0LA_1LE0LA_1LB1LE_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0RA_1RE0RA_1RB1RE_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_17 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD1RF_1LE---_1LA0LF_0LE0LA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD1LF_1RE---_1RA0RF_0RE0RA_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_18 : ~halts (TM_from_str "1RB1RB_0RC1LF_0LD1RF_1RC1LE_1LD0LD_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RF_0RD1LF_1LC1RE_1RD0RD_0LG1LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_19 : ~halts (TM_from_str "1RB1RB_1LA0LC_0RE1LD_0LE1LB_1RF0LE_0RG---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA0RC_0LE1RD_0RE1RB_1LF0RE_0LG---_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_20 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RD1RC_1LE0RG_1RB0LF_1LE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LD1LC_1RE0LG_1LB0RF_1RE0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_21 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD0RC_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1RD0LC_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3095_22 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RE0LD_1RC1LF_---1RA_0RF0LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0LE0RD_1LC1RF_---1LA_0LF0RA_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_23 : ~halts (TM_from_str "1RB1RB_1LC1LF_0LA1RD_1RF1RE_1RD0RG_1LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RF_0RA1LD_1LF1LE_1LD0LG_1RA0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3095_24 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0RE0LB_1LD1LF_1LG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0LE0RB_1RD1RF_1RG---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
