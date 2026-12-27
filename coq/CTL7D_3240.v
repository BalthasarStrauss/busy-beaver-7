(* CTL7D_3240.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3240) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_0RG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_0LG0RB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA---_1RB0LE_1LD0LD_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA---_1LB0RE_1RD0RD_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_02 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RA_---0RE_1RB1LF_1LG0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LA_---0LE_1LB1RF_1RG0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0LE_1LE0LC_1RF0RA_0LD0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD0RE_1RE0RC_1LF0LA_0RD0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_04 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RF1RD_1LA0RC_1LB1LA_1RD---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_0LF1LD_1RA0LC_1RB1RA_1LD---_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_05 : ~halts (TM_from_str "1RB1LE_0LC0RC_1LA1RD_1LD1RA_---1LF_1LA0LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1RA1LD_1RD1LA_---1RF_1RA0RG_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_06 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_0LG1RA_1RF0LA_1LC0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_0RG1LA_1LF0RA_1RC0LD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3240_07 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LF1RD_1LA1RF_0RB0LA_1LG1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_0RF1LD_1RA1LF_0LB0RA_1RG1LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RG_0LA0RF_0LA0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LG_0RA0LF_0RA0RE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LD_1LC0RE_1RG0LF_0LA0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RD_1RC0LE_1LG0RF_0RA0RG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3240_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RG_1LA0RG_1LF1LB_1LG1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LG_1RA0LG_1RF1RB_1RG1RG_1LD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RB_1LA1RF_0LA1LD_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LB_1RA1LF_0RA1RD_---0LG_1RE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_12 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1LC_1LB0RC_1LG0LF_1LC0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1RC_1RB0LC_1RG0RF_1RC0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_13 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1LC_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD1RC_1RA0LC_1RF0RG_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_1LA1RD_1RC0LA_1LB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LF_1RA1LD_1LC0RA_1RB0LG_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_15 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LC0RB_0LA0RF_1LD0LD_0RG1LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RC0LB_0RA0LF_1RD0RD_0LG1RE_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_16 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RG_1LE0LE_1RA1LF_0LA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LG_1RE0RE_1LA1RF_0RA1RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_17 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_0LE---_0LG1LF_0LD1LA_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_0RE---_0RG1RF_0RD1RA_1RA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_18 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RA_0LA---_1LF0LG_0RC0LE_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LA_0RA---_1RF0RG_0LC0RE_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_19 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_1LA1LD_0LD0LG_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_1RA1RD_0RD0RG_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_20 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD1RC_1LA1RG_1LA0LA_---0RD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD1LC_1RA1LG_1RA0RA_---0LD_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_21 : ~halts (TM_from_str "1RB1LE_1LC0LC_0RD1RC_1LE1LF_1LA0LD_1LG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_0LD1LC_1RE1RF_1RA0RD_1RG0LE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3240_22 : ~halts (TM_from_str "1RB1LE_1LC0LD_0LE1LD_1LB1RE_0RF0RD_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_0RE1RD_1RB1LE_0LF0LD_1LG0LD_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3240_23 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_---1RD_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_---1LD_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3240_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LD_0RE---_0RG1RF_0LG1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RD_0LE---_0LG1LF_0RG1RG_1RF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
