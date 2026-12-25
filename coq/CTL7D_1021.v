(* CTL7D_1021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1021) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RB0LE_1RF1LE_0RG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_1LB0RE_1LF1RE_0LG1RD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_01 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1RA_---0RE_0LA1RF_1LG1LB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD1LA_---0LE_0RA1LF_1RG1RB_0RE1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_02 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD1RG_1RF0LE_---0LF_0LG0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD1LG_1LF0RE_---0RF_0RG0RG_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_03 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0RB_---1LE_1LG1RF_1RA1LA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0LB_---1RE_1RG1LF_1LA1RA_0RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_04 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RE_1LF0RC_1RD0RA_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LE_1RF0LC_1LD0LA_1LA0RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_05 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD0RB_1LE1RF_1LB0LE_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_1LD0LB_1RE1LF_1RB0RE_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_06 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LF1LA_1LG0RE_1RF1LB_1RD1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_1RF1RA_1RG0LE_1LF1RB_1LD1LF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RA1LD_1RE0LC_1RA1RF_0LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1LA1RD_1LE0RC_1LA1LF_0RA0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1021_08 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1LF_1LE0LC_0LA1LC_1RE0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD1RF_1RE0RC_0RA1RC_1LE0LG_1RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1021_09 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD0RB_1LE0LG_1LA0LC_1LG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_0RD0LB_1RE0RG_1RA0RC_1RG0LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA0RF_1LG1LE_0RC0LA_1RD1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA0LF_1RG1RE_0LC0RA_1LD1RF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_11 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE1RE_1RB1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE1LE_1LB1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_12 : ~halts (TM_from_str "1RB0LB_1LC---_1RD0LD_1LE0RF_1RF0LG_0RC0RE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LD0RD_1RE0LF_1LF0RG_0LC0LE_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_13 : ~halts (TM_from_str "1RB0LB_1LC0LA_1LD0RA_0RE0LA_1RC1RF_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1RD0LA_0LE0RA_1LC1LF_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_14 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0RD_---1RC_1RC1RF_0RG0LB_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0LD_---1LC_1LC1LF_0LG0RB_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_15 : ~halts (TM_from_str "1RB0LB_1LC0LF_---1LD_1RE0LF_1RA0RD_1LD1LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_---1RD_1LE0RF_1LA0LD_1RD1RG_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_16 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LF1LA_0LC0RE_1LA0RF_0LA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RF1RA_0RC0LE_1RA0LF_0RA0RG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_17 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF1LA_0RC0LE_1LD1LG_1LE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LF1RA_0LC0RE_1RD1RG_1RE0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1RE1LF_1RA0LF_0LG0RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---0RD_1LE1RF_1LA0RF_0RG0LD_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_19 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1RB0LA_1LD1RF_0RG1LA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1LB0RA_1RD1LF_0LG1RA_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_20 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE1LD_1RE---_1LG0RB_0RB0RA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0RE1RD_1LE---_1RG0LB_0LB0LA_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_21 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE1RD_0RG1RE_1LB0RF_1RC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE1LD_0LG1LE_1RB0LF_1LC1RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1021_22 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RC0LD_1LE1RF_1RF1LG_1LA1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LC0RD_1RE1LF_1LF1RG_1RA1LD_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_23 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LF1LD_1LA1LE_---0LC_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1RF1RD_1RA1RE_---0RC_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1021_24 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LC1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1RC1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
