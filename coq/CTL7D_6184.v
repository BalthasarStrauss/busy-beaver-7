(* CTL7D_6184.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6184) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD---_0LD1RA_1LE0RF_1RC0RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD---_0RD1LA_1RE0LF_1LC0LG_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_0LG0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RC_0RC0RF_0RG0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RE_0LC1RG_1LF1RD_1LA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LE_0RC1LG_1RF1LD_1RA---_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_03 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD---_0LD1RA_0RF0RE_0RB0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD---_0RD1LA_0LF0LE_0LB0RG_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LF_1LA1RG_0RG0LC_1RC0LA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RF_1RA1LG_0LG0RC_1LC0RA_0LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_05 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0LE_1LE1RF_0RA0LB_1RD1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0RE_1RE1LF_0LA0RB_1LD1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6184_06 : ~halts (TM_from_str "1RB1LG_0LC1LC_1RE0LD_1LC1LB_---0RF_1RG1LF_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RC_1LE0RD_1RC1RB_---0LF_1LG1RF_1RA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_07 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0RE_0LD1RC_0LE1RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD0LE_0RD1LC_0RE1LF_1LG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RA1LD_0LC0RE_---1RF_1RB0RB_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LA1RD_0RC0LE_---1LF_1LB0LB_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_09 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LD_1RE0LA_0RF1LF_0LB0RB_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_---1RD_1LE0RA_0LF1RF_0RB0LB_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RC_0RE1RD_1LF0LA_1LA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0LC_0LE1LD_1RF0RA_1RA---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_11 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RA_1LE0LC_1LF1LD_0RG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0LA_1RE0RC_1RF1RD_0LG---_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6184_12 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LA1LD_1LC0LC_1LF0RF_1LG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RA1RD_1RC0RC_1RF0LF_1RG1RA_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_13 : ~halts (TM_from_str "1RB1RA_0RC1LD_1RD0RA_1LB1LE_---1LF_0LG0LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1LD0LA_1RB1RE_---1RF_0RG0RF_1RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_14 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_15 : ~halts (TM_from_str "1RB1RB_0RC0LG_0RD1RC_1LD0LE_1LF0RE_1LB0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RG_0LD1LC_1RD0RE_1RF0LE_1RB0LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_16 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RF0LE_---0LD_1RG0RE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LF0RE_---0RD_1LG0LE_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_17 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0LG_0LD1RA_0RB1RF_1LA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0RG_0RD1LA_0LB1LF_1RA0RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_18 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD0RA_1LE1LA_1LF1RB_0LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD0LA_1RE1RA_1RF1LB_0RG0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_19 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LC1LA_1RG1LF_0RB0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RC1RA_1LG1RF_0LB0LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_20 : ~halts (TM_from_str "1RB1RC_1RC0RE_1RD---_1LE1RA_1LF0RE_1LG0LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1LD---_1RE1LA_1RF0LE_1RG0RA_0RF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_21 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0LB_0RF0RE_0RB0LG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0RB_0LF0LE_0LB0RG_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_22 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_0RE---_1LE0LC_0RG0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_0LE---_1RE0RC_0LG0LF_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_23 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LD1RE_1RG1LF_0RB0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RD1LE_1LG1RF_0LB0LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6184_24 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RG1RE_0RD1LF_0RB0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LG1LE_0LD1RF_0LB0LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
