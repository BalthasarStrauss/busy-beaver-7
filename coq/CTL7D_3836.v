(* CTL7D_3836.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3836) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1LB_1LA1LC_1RG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1RB_1RA1RC_1LG1LB_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_1LA0LA_0LD0LD_0LA0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LD_1RA0RA_0RD0RD_0RA0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1RA---_0LD0LF_1LA0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1LA---_0RD0RF_1RA0RE_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RE_1LA1LD_1RF0LE_1RC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LE_1RA1RD_1LF0RE_1LC1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3836_04 : ~halts (TM_from_str "1RB1LE_0RC1LA_0LD0RF_1RE0RG_1LB0LG_1RG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0RD0LF_1LE0LG_1RB0RG_1LG1LC_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_05 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_1LA1LD_0LD0LG_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_1RA1RD_0RD0RG_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LE_1RE0RD_0LB0LC_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RE_1LE0LD_0RB0RC_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3836_07 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0RF_0RE0LD_1LF0LF_1RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0LF_0LE0RD_1RF0RF_1LA1LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LD0LF_0LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RD0RF_0RG0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RE_0RA0LF_1LF1LG_0LA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LE_0LA0RF_1RF1RG_0RA1RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RB_1LA1LD_1LF---_1LG0LF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LB_1RA1RD_1RF---_1RG0RF_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0RD_1LA0RE_0LA0RG_---1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0LD_1RA0LE_0RA0LG_---1RD_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_12 : ~halts (TM_from_str "1RB1LE_1LC---_0RG1RD_0RF0LA_0LD0LE_1RC0LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LG1LD_0LF0RA_0RD0RE_1LC0RA_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_0LG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_0RG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF1LG_0RC0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF1RG_0LC0RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LE1LD_1RA0LC_1RB1LC_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RE1RD_1LA0RC_1LB1RC_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_16 : ~halts (TM_from_str "1RB1LE_1LC0RG_---1RD_1LB0LA_0LF1LD_0RG0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_---1LD_1RB0RA_0RF1RD_0LG0RF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_17 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RF1RD_0RF0LA_1LA0LG_0RA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LF1LD_0LF0RA_1RA0RG_0LA1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_18 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LC_1LE0RB_---0LF_0LB0LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RC_1RE0LB_---0RF_0RB0RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_19 : ~halts (TM_from_str "1RB1LE_1LC1RC_---1LD_0RA1RF_1LA0LA_0RE1RG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_---1RD_0LA1LF_1RA0RA_0LE1LG_0LG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_20 : ~halts (TM_from_str "1RB1LE_1LC1RF_---0RD_1RB0LE_1LA1LB_0RG0LC_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_---0LD_1LB0RE_1RA1RB_0LG0RC_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_21 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RE_1LE0LG_0LF0LB_---0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD1LE_1RE0RG_0RF0RB_---0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3836_22 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RA_0LG1LB_1RF0LD_---1RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LA_0RG1RB_1LF0RD_---1LG_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_23 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD---_0LE0RF_1LA1RF_0RD0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD---_0RE0LF_1RA1LF_0LD0LG_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3836_24 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RA_1LE0LD_1LF1LC_1RG---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LA_1RE0RD_1RF1RC_1LG---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
