(* CTL7D_067.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 67) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_1LE0LB_---0LF_1LG1LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LG_1RE0RB_---0RF_1RG1RF_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1LA0RA_1RF0LA_1RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1LF_1RA0LA_1LF0RA_1LG---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD---_1RF1LA_1LF1LE_1RG0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD---_1LF1RA_1RF1RE_1LG0RD_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1LG_1RE1RD_1LF0RC_---1LA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1RG_1LE1LD_1RF0LC_---1RA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RG_0LF0RE_1LA0RF_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LG_0RF0LE_1RA0LF_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LG_0RB0LA_0LF0LG_1RA---_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RG_0LB0RA_0RF0RG_1LA---_1LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD---_0LA0RG_1LA1LF_1RD1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD---_0RA0LG_1RA1RF_1LD1RE_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LB_1LD1RA_1LC0LA_1RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0RB_1RD1LA_1RC0RA_1LD0LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1LC_0LB1LA_0LF0LG_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1RC_0RB1RA_0RF0RG_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1LC_0LB1LA_1LF0LG_0LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1RC_0RB1RA_1RF0RG_0RG---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RG_0RE1LD_---1LF_0LA1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LG_0LE1RD_---1RF_0RA1RG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RG_0RE1LD_---1LF_1RF1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LG_0LE1RD_---1RF_1LF1RG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LB_1LA1RF_0LA0LD_0RC0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RB_1RA1LF_0RA0RD_0LC0LB_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_067_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LD0LA_0RC1LF_0RF1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RD0RA_0LC1RF_0LF1RC_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_067_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LD0LA_0RC1LF_1RD1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RD0RA_0LC1RF_1LD1RC_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LB_1LE---_1LA1LF_0LA1LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RB_1RE---_1RA1RF_0RA1RG_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RA_1LA---_1RG0LF_0LA1LA_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LA_1RA---_1LG0RF_0RA1RA_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_0LA0LE_1LD1LA_1RF0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LF_0RA0RE_1RD1RA_1LF0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_18 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RF_1LA---_0LB1LB_0LF1RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LF_1RA---_0RB1RB_0RF1LG_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RG_1RE0RD_0LF0LB_---1LE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD0LG_1LE0LD_0RF0RB_---1RE_1RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_20 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1RA_0LA0RB_1RF0LF_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1LA_0RA0LB_1LF0RF_1LG0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_21 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RG_1LE1RF_0LB1LE_1LA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LG_1RE1LF_0RB1RE_1RA1LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_22 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD1RG_1LA0RC_0RF0LA_1LD---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD1LG_1RA0LC_0LF0RA_1RD---_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_23 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RF_0LE0RE_0RF1LF_1LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD0LF_0RE0LE_0LF1RF_1RG0RA_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_24 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RG_1LA0RD_---0LF_1LG1LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD0LG_1RA0LD_---0RF_1RG1RF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
