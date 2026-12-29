(* CTL7D_6556.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6556) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_00 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA1LG_1RG0LC_1LC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA1RG_1LG0RC_1RC0LE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6556_01 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_1RE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_02 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RG_1LE0RG_1RF1RB_1LE0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LG_1RE0LG_1LF1LB_1RE0RD_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_03 : ~halts (TM_from_str "1RB1LF_0RC0RA_0RD0RC_1RE0LG_1LB---_0LF1LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_0LD0LC_1LE0RG_1RB---_0RF1RA_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD0RF_1LE0LE_1RA0LD_1RD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1LD0LF_1RE0RE_1LA0RD_1LD0LG_---1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LC_0LE0RB_1RF1LA_1LG1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LD0RC_0RE0LB_1LF1RA_1RG1LC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA1RD_1RC1RE_0RD0LC_0LE0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RA1LD_1LC1LE_0LD0RC_0RE0LE_0LA---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_07 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_0LE0RD_0LA1LE_1RE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1LB_0RE0LD_0RA1RE_1LE0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6556_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0RA_0LE1LG_1LB1LD_0RC---_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0LA_0RE1RG_1RB1RD_0LC---_1RD0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_09 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LE0RD_1LB0RC_1RD0LF_1RD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RE0LD_1RB0LC_1LD0RF_1LD0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_0RD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RF_1LE1RB_0LC1RC_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD1LF_1RE1LB_0RC1LC_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6556_12 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RF_0LE1LB_0LC1RC_0RA0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA1LF_0RE1RB_0RC1LC_0LA0LF_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RC1RF_1RD---_0RB0LA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LC1LF_1LD---_0LB0RA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_14 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LF1RD_0RC0LE_0LF1LB_1RB1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1RF1LD_0LC0RE_0RF1RB_1LB1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_15 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_1LA0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_16 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LC0RD_1RE---_1LF0LF_0RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RC0LD_1LE---_1RF0RF_0LA0RG_1RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_17 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0LB1LC_0RA1LG_1RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0RB1RC_0LA1RG_1LA1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0LE0LC_1RC0LG_0RB1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0RE0RC_1LC0RG_0LB1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_0LE0LE_1LB0LC_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_0RE0RE_1RB0RC_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_20 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_0LD1LE_1LA0LB_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_0RD1RE_1RA0RB_1RD0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_21 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1RD_0RE0LG_1RC---_1RA0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1LD_0LE0RG_1LC---_1LA0RD_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_22 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LE0RD_1LG0RB_0RB0RF_1LD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RE0LD_1RG0LB_0LB0LF_1RD0RF_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_23 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RB1LD_0LE1LA_1LA---_0RC1RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LB1RD_0RE1RA_1RA---_0LC1LG_1LF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6556_24 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RE1LF_1RG0RA_0LB0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LE1RF_1LG0LA_0RB0LC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
