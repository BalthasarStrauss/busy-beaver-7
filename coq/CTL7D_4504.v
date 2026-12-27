(* CTL7D_4504.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4504) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LF_1LE1RG_0LF1LF_1RA0LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RF_1RE1LG_0RF1RF_1LA0RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC1RD_1RA1LA_0LF1LG_1RA1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RC1LD_1LA1RA_0RF1RG_1LA1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_0RA0LA_1LF---_0LD1LE_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0RG_0LA0RA_1RF---_0RD1RE_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4504_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RD1RC_0LE1LF_1LG0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LD1LC_0RE1RF_1RG0RF_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RE1LD_1LC1RF_0RA1LE_1LG0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LE1RD_1RC1LF_0LA1RE_1RG0LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_1LA1LE_0RA1LC_1LD1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_1RA1RE_0LA1RC_1RD1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_06 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD1RC_1LB1RE_1RF0RA_1LA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1LD1LC_1RB1LE_1LF0LA_1RA0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_07 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RB_1LE1LG_1LA1RE_---0LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0LD1LB_1RE1RG_1RA1LE_---0RD_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_08 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD1RC_1RE0RD_1LE0LF_0LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD1LC_1LE0LD_1RE0RF_0RG1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_09 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LD0LC_1RE1LA_---0RF_0RF1RC_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RD0RC_1LE1RA_---0LF_0LF1LC_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1LE0RA_0RF1LB_1RD1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1RE0LA_0LF1RB_1LD1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_11 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_1LF1LE_1LA1LC_1LB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_1RF1RE_1RA1RC_1RB0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4504_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LC0LD_1LF1LA_1LD0RB_1RD1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RC0RD_1RF1RA_1RD0LB_1LD1RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1LC1RA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1RC1LA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1LD_1RD1LE_1RC1LB_1RA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LF1RD_1LD1RE_1LC1RB_1LA0RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_15 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0RD_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0LD_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_16 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0RE_0RF1LC_---0LC_1RA1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD0LE_0LF1RC_---0RC_1LA1RG_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_17 : ~halts (TM_from_str "1RB0RB_0LB1LC_0LD1LG_1RE---_0RE0RF_1LA0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1RC_0RD1RG_1LE---_0LE0LF_1RA0RC_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_18 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0LE_0LA0RA_1LE1LF_1LG---_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD0RE_0RA0LA_1RE1RF_1RG---_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_19 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1LB_0RD0RE_1LF0LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_---1RB_0LD0LE_1RF0RB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_20 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_0LE0RE_1LB0RF_0RG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_0RE0LE_1RB0LF_0LG1RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_21 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LF_0LE1RD_0RG0LF_1LC1LF_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RF_0RE1LD_0LG0RF_1RC1RF_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4504_22 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1LF1RG_0LA1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1RF1LG_0RA1RA_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_23 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RD_0RF1RA_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD1LD_0LF1LA_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4504_24 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RF_1RB1LE_1LG1RF_1RC0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LF_1LB1RE_1RG1LF_1LC0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
