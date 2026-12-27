(* CTL7D_3221.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3221) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1LG_1LA1LC_1RA1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1RG_1RA1RC_1LA1LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_01 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LE1RD_1LD1RB_1LA---_0LB0LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RE1LD_1RD1LB_1RA---_0RB0RG_0RB0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_02 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LE1RD_0RE0RG_1LF0RA_1LA0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0RE1LD_0LE0LG_1RF0LA_1RA0RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3221_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG0RD_1LE1RB_1LF1LD_1RE1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG0LD_1RE1LB_1RF1RD_1LE1RA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE1RG_1RA1LE_0LF0LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE1LG_1LA1RE_0RF0RE_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LC_1RE1LA_1LC0RG_0RG0LD_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RC_1LE1RA_1RC0LG_0LG0RD_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_06 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1RE---_0LA1LE_1LE1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1LE---_0RA1RE_1RE1RG_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RA_1LE0LE_1LF0LD_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LA_1RE0RE_1RF0RD_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD1RG_1RE0RG_0LA0RA_1LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD1LG_1LE0LG_0RA0LA_1RA1RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1LE0RE_0LF1RG_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LD_1RE0LE_0RF1LG_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1LA_1LE1LC_0RA0LC_1LB---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1RA_1RE1RC_0LA0RC_1RB---_0LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_11 : ~halts (TM_from_str "1RB0LF_0RC1LB_0RD0RA_1LC1LE_0LF1RF_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_0LD0LA_1RC1RE_0RF1LF_1RG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_12 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LD1RD_0RE0RG_1LF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0RD1LD_0LE0LG_1RF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_13 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1RB0RF_0RD1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1LB0LF_0LD1RC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_14 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1LA_1LE1RC_1LB0LE_0LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1RA_1RE1LC_1RB0RE_0RG0RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3221_15 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1LG_1LE0RB_0LA1LF_1LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1RG_1RE0LB_0RA1RF_1RG0RD_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3221_16 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RG_1LE0RE_0RB1LF_1LD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LG_1RE0LE_0LB1RF_1RD0RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_17 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RE_1RE0LB_0LA1LE_1RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LE_1LE0RB_0RA1RE_1LC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_18 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD---_0LD1LA_1LD0RF_1RG1LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD---_0RD1RA_1RD0LF_1LG1RF_0LB0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RF_1LE1RG_1RF1LF_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LF_1RE1LG_1LF1RF_1LA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_20 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD---_1LE1RA_1LA0LE_1RG1LA_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0RD---_1RE1LA_1RA0RE_1LG1RA_0LD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_21 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD---_0LE0RF_1LF1LD_0RB1LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD---_0RE0LF_1RF1RD_0LB1RE_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_0LE1LF_1LF1LD_0RB1LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD---_0RE1RF_1RF1RD_0LB1RE_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_23 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE---_1RF0LC_1LA1RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD0RA_0LE---_1LF0RC_1RA1LG_0RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3221_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE1RD_1LA0RB_---1LD_1LG0LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE1LD_1RA0LB_---1RD_1RG0RB_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
