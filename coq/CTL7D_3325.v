(* CTL7D_3325.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3325) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_0RG0LE_1RA0LD_0LD1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_0LG0RE_1LA0RD_0RD1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD---_1RE0LG_1LF0RA_0LC1LD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD---_1LE0RG_1RF0LA_0RC1RD_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD---_1RE0LG_1LF0RA_1RF1LD_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD---_1LE0RG_1RF0LA_1LF1RD_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_0RF0LA_0RF1RB_1LD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_0LF0RA_0LF1LB_1RD0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0RE_1LB0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0LE_1RB0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_05 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RE_0LA0LB_1LF1RF_1RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LE_0RA0RB_1RF1LF_1LG0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3325_06 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_1RB1LB_1LA0RC_0LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA1LE_1LB1RB_1RA0LC_0RG0RC_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3325_07 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RB_0LA0LE_0LF1LC_---1LG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LB_0RA0RE_0RF1RC_---1RG_1LC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_---1LE_1LC0LG_1RB1LD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LF_---1RE_1RC0RG_1LB1RD_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RA_---1RE_1RB1LF_1LG0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LA_---1LE_1LB1RF_1RG0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_10 : ~halts (TM_from_str "1RB1LE_0LB1LC_0LD1LC_1RE0LG_1RA0RF_---0RC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1RC_0RD1RC_1LE0RG_1LA0LF_---0LC_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_11 : ~halts (TM_from_str "1RB1LE_0LC---_1LD0LD_1RE0LC_1RF0RD_1LG0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RD0RD_1LE0RC_1LF0LD_1RG0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_12 : ~halts (TM_from_str "1RB1LE_0LC---_1RF1LD_0RE0LA_1LC0LE_1RG0RC_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LF1RD_0LE0RA_1RC0RE_1LG0LC_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_13 : ~halts (TM_from_str "1RB1LE_0LC0RA_1RD1LC_0LA1RA_0RF0LC_---0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_1LD1RC_0RA1LA_0LF0RC_---0LG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_14 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0LD_1LC0RG_1RD1LF_1RB---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0RD_1RC0LG_1LD1RF_1LB---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_15 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RA1LD_1LE0LG_0LC0LA_0RA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1LA1RD_1RE0RG_0RC0RA_0LA0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3325_16 : ~halts (TM_from_str "1RB1LE_0LC0RG_---1RD_0RE1RD_1LF1LA_1RG1LF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_---1LD_0LE1LD_1RF1RA_1LG1RF_0LC0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_17 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LF1LD_1RA0LC_---1RF_0RE1RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RF1RD_1LA0RC_---1LF_0LE1LA_1RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_18 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_1LE0RE_1RA0LF_0LE0RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_1RE0LE_1LA0RF_0RE0LC_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_19 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_1LE0RG_0LA1LF_1LC0RA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RD_1RE0LG_0RA1RF_1RC0LA_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_20 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0LC_0LA0RG_0RE1RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0RC_0RA0LG_0LE1LB_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_21 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RF_0LB1LG_0RF1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LF_0RB1RG_0LF1RD_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_22 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1LE_1LC1RF_1LA0LA_0RD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1RE_1RC1LF_1RA0RA_0LD0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3325_23 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD---_1LA0RG_1LB0LF_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD---_1RA0LG_1RB0RF_1RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3325_24 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA---_1RF0RG_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA---_1LF0LG_0RA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
