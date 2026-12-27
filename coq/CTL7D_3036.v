(* CTL7D_3036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3036) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3036_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_1LA0LD_1RB1RF_0RD0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LC_1RA0RD_1LB1LF_0LD0LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LF_1LC0LE_1LA0LD_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RF_1RC0RE_1RA0RD_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LC_1LC0LE_0LB1LG_1RB1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RC_1RC0RE_0RB1RG_1LB1RA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RA_1RC0LE_1LC1LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LA_1LC0RE_1RC1RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_1LE1LA_0RF0RA_0LB1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD---_1RE1RA_0LF0LA_0RB1LG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LC_0LC0RE_0LF---_1LC0RA_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RC_0RC0LE_0RF---_1RC0LA_1LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RB_0LF0LE_0LA1RD_1LA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LB_0RF0RE_0RA1LD_1RA1RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA0RA_1RA1LA_0LG1LF_0LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_0RA0LA_1LA1RA_0RG1RF_0RA0RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3036_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1RB0LB_1RF1LB_0RE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LA_1LB0RB_1LF1RB_0LE0RG_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_09 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD0RA_1LE0RF_1RC1LF_0RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1LD0LA_1RE0LF_1LC1RF_0LG1RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RE_1LG1LC_0RB0RF_1LE---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LE_1RG1RC_0LB0LF_1RE---_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RG_0RE0LA_1LF---_1RB0LB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LG_0LE0RA_1RF---_1LB0RB_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_12 : ~halts (TM_from_str "1RB0LE_0LC---_0RD1LC_1RC1LE_1RF0LF_0RG1LA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_0LD1RC_1LC1RE_1LF0RF_0LG1RA_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_13 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RF1RD_1LE1RG_1LC0LB_1LA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_1LF1LD_1RE1LG_1RC0RB_1RA0RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_14 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LA0RC_0RA1LF_0LG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RA0LC_0LA1RF_0RG0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_15 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LB0RC_1LF1RE_---0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RB0LC_1RF1LE_---0RG_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_16 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RD1RC_1LE---_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0LD1LC_1RE---_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3036_17 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_1LA1LD_1LF0RF_1RG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_1RA1RD_1RF0LF_1LG1LA_0RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_18 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA---_0RF0LF_1LG1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA---_0LF0RF_1RG1LG_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RB_1LA0RE_1RF0LA_0RG0LA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LB_1RA0LE_1LF0RA_0LG0RA_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_20 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LE1LC_1LA1LF_1LD---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LG_0RE1RC_1RA1RF_1RD---_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_21 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RF_1LE1RG_1LA0LF_0LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LF_1RE1LG_1RA0RF_0RE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_22 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RG_0LE0LD_0LG0RF_0LC---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LG_0RE0RD_0RG0LF_0RC---_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_23 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1LF_1LA0RF_1LF---_1RG1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1RF_1RA0LF_1RF---_1LG1RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3036_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA0RF_1LF1RE_0LA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA0LF_1RF1LE_0RA0RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
