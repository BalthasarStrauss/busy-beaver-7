(* CTL7D_3701.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3701) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_00 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RB_1RE---_1LF1RG_1RD1LA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LB_1LE---_1RF1LG_1LD1RA_1RF0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_01 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD---_1RE0RB_1LA0RG_1LG0LF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD---_1LE0LB_1RA0LG_1RG0RF_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_02 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD1RA_1RE0RA_1LF1RG_0LA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD1LA_1LE0LA_1RF1LG_0RA0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3701_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RG_0LA0RE_1LD---_1LA0RE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LG_0RA0LE_1RD---_1RA0LE_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_1LG1LF_1LA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_1RG1RF_1RA0RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_05 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD1LG_0RA0RE_1LF1RB_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD1RG_0LA0LE_1RF1LB_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3701_06 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LE_1LA1LD_1RG1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RE_1RA1RD_1LG1LA_1LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RG_---0LE_0LG0LF_1LA1LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LG_---0RE_0RG0RF_1RA1RC_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_08 : ~halts (TM_from_str "1RB0LF_1RC1LF_0LC1RD_1RE0RA_1LB0RF_1RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0RC1LD_1LE0LA_1RB0LF_1LG0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_09 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RA_0RC1LE_0LG1LC_0RE0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LA_0LC1RE_0RG1RC_0LE0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_10 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1RD_1RE---_0RC0RC_1LG1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1LD_1LE---_0LC0LC_1RG1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1RD_1RE---_1LF0RC_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1LD_1LE---_1RF0LC_1RG0RC_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_12 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LD1RC_---1LE_1RF1LA_1RA0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1RD1LC_---1RE_1LF1RA_1LA0RF_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_13 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD0LC_0RE0LE_1LF0RC_1LB---_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LD0RC_0LE0RE_1RF0LC_1RB---_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_14 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD1LC_1LB0RC_1LF0LA_---0LA_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LD1RC_1RB0LC_1RF0RA_---0RA_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_15 : ~halts (TM_from_str "1RB0LG_0LC1LG_0LD1RC_1RF1RE_0RC1LF_1LE1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_0RD1LC_1LF1LE_0LC1RF_1RE1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_16 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1RG_0LF0RD_0LA0LF_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1LG_0RF0LD_0RA0RF_1RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_17 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD1RE_1LB1LD_---0RF_1RA1RF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD1LE_1RB1RD_---0LF_1LA1LF_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_18 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RA_1LE0RC_0LA0LD_---1RB_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1LA_1RE0LC_0RA0RD_---1LB_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_19 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD---_0RE0RA_1LF1RB_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD---_0LE0LA_1RF1LB_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RG_1RE0RD_0LC1RF_1RD---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LG_1LE0LD_0RC1LF_1LD---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3701_21 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0RD_1RE0RG_0LE1RF_1LA---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0LD_1LE0LG_0RE1LF_1RA---_1RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3701_22 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RG_1LE---_1LA0LC_1RE0RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD0LG_1RE---_1RA0RC_1LE0LA_0LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_23 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD1RF_0RE---_1RF1LG_1LA1RB_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD1LF_0LE---_1LF1RG_1RA1LB_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3701_24 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LF_0LE1RC_1RC1LE_0RE1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0RF_0RE1LC_1LC1RE_0LE1RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
