(* CTL7D_4808.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4808) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4808_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1LE_1RF0RG_1LG1RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_---1RE_1LF0LG_1RG1LE_1LE0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RG1RC_1LA0LA_1LD---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LG1LC_1RA0RA_1RD---_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LF1LD_1LE0RD_1LA0LB_1LG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RF1RD_1RE0LD_1RA0RB_1RG1LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RE1LD_0LE0RC_1RF0LA_1RB---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LE1RD_0RE0LC_1LF0RA_1LB---_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RF0LD_0LE0LG_1LB1LA_0RA0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LF0RD_0RE0RG_1RB1RA_0LA0LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_05 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RA1LD_1LC0LC_0RF1RE_0RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LA1RD_1RC0RC_0LF1LE_0LG1LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_1RC1LA_1LG1RF_1LF0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_1LC1RA_1RG1LF_1RF0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_07 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA1RD_1LF1RC_1LG0RD_0LA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA1LD_1RF1LC_1RG0LD_0RA0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_1LA1RF_1LG0RB_1LE1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1LB_1RA1LF_1RG0LB_1RE1LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0RB_0RB0LF_1LD0RF_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0LB_0LB0RF_1RD0LF_1RG1RA_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LF1LD_1RB0LC_0RB1RB_---1LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0RF1RD_1LB0RC_0LB1LB_---1RG_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG1LD_0RA0LC_1LA---_0RD1RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG1RD_0LA0RC_1RA---_0LD1LA_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LE0RD_1RD0RB_1LF1LE_0LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RE0LD_1LD0LB_1RF1RE_0RD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_13 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RG_0LE1LE_1RF0LD_0RE1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD1LG_0RE1RE_1LF0RD_0LE1LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_14 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RG_1LA1RB_1RF1LA_1LB---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LG_1RA1LB_1LF1RA_1RB---_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_15 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RB_0RB1LA_0RC1LA_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LB_0LB1RA_0LC1RA_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0LF_0LE1LD_1RA0LC_0LE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0RF_0RE1RD_1LA0RC_0RE1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0LF_0LE1LD_1RA0LC_1LC1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0RF_0RE1RD_1LA0RC_1RC1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1LE1LD_1LA1RC_0RG1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1RE1RD_1RA1LC_0LG1LE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1RG0LA_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1LG0RA_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4808_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LF_0LD0LG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RF_0RD0RG_0RA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RF_1LE0RC_1LA0LD_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LF_1RE0LC_1RA0RD_1RA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_22 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD0RE_1RF1LE_0LD1LD_1RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD0LE_1LF1RE_0RD1RD_1LG1LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_23 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1RF_1RF1LE_0LD1LD_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1LF_1LF1RE_0RD1RD_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4808_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0LA1LA_1RA0LA_0RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0RA1RA_1LA0RA_0LG1LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
