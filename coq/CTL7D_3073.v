(* CTL7D_3073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3073) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0RF_1RE0LD_1LA0RA_1RD0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0LF_1LE0RD_1RA0LA_1LD0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_01 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LC1RD_0RE0RF_1LF---_1LA0LA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0RC1LD_0LE0LF_1RF---_1RA0RA_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD---_1LE1RG_1RG1LF_0LE0RA_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD---_1RE1LG_1LG1RF_0RE0LA_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_03 : ~halts (TM_from_str "1RB0LF_1LC---_1LG1LD_0RE1LA_1LC1RD_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RG1RD_0LE1RA_1RC1LD_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LC_0RE1RD_1LF1RE_0LC1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1RC_0LE1LD_1RF1LE_0RC1RG_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_1LE0LD_0RA0LA_0RG1LB_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---0RD_1RE0RD_0LA0RA_0LG1RB_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3073_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LD_0LE1LF_1RA1LG_0LA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD1RD_0RE1RF_1LA1RG_0RA0RE_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA1LD_0LE---_1LB1LG_1RC0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA1RD_0RE---_1RB1RG_1LC0RD_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD1LA_1LE0RC_0LA---_1LG0LC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LD1RA_1RE0LC_0RA---_1RG0RC_1RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1LG_1RA---_0LG0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1RG_1LA---_0RG0RA_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LG1LA_1RB1RE_1RD0LC_1LA0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RG1RA_1LB1LE_1LD0RC_1RA0RE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0RF0RE_1RA1LA_1LB1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0LF0LE_1LA1RA_1RB1RG_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LF0RA_0LC1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RF0LA_0RC1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA---_1LG0LD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LB1RA_1RA---_1RG0RD_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_1LA0LC_1RF1RE_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG0RD_1RA0RC_1LF1LE_1LA1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LF1RD_---1RE_1RC0LG_0LG1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RF1LD_---1LE_1LC0RG_0RG1RF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0RE0LG_0RA1RF_1LC1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA1RD_0LE0RG_0LA1LF_1RC1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_17 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE1RD_0RG1RC_1LF1LE_0LA1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE1LD_0LG1LC_1RF1RE_0RA1RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_18 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1LE0RC_0LF---_1RG0LB_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1RE0LC_0RF---_1LG0RB_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_19 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE0LD_0LC1LA_0RC1RF_1LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE0RD_0RC1RA_0LC1LF_1RC1RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_20 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LA0RD_1RG1RE_1LF1RD_---1LA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_0RA0LD_1LG1LE_1RF1LD_---1RA_0RD0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3073_21 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD1LA_1LE1RD_1LF0RE_1LG1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD1RA_1RE1LD_1RF0LE_1RG1RC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3073_22 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LA0LD_1LB1RA_1LD1RF_0LG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1RA0RD_1RB1LA_1RD1LF_0RG0LE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3073_23 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA0RD_1LF0RE_0RB1RG_0LC1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RA0LD_1RF0LE_0LB1LG_0RC1RA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3073_24 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LG1LD_1RC1LE_0RA0LC_1RE1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RG1RD_1LC1RE_0LA0RC_1LE1LC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
