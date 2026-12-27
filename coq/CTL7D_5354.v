(* CTL7D_5354.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5354) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RA1LD_1LE0RF_0LC0LE_1RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0LA1RD_1RE0LF_0RC0RE_1LC1RG_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1LA_0LE---_1RG0LC_1RE1LF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD1RA_0RE---_1LG0RC_1LE1RF_1RA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD0RG_1LE1LE_1LF0LF_1LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0LD0LG_1RE1RE_1RF0RF_1RA1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5354_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1LC1LD_1RF1RA_0LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1RC1RD_1LF1LA_0RB1LG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0RD_---0RC_1LA0RG_1LC0LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0LD_---0LC_1RA0LG_1RC0RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE1RD_---0RC_0LF0RF_0RA0LB_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RE1LD_---0LC_0RF0LF_0LA0RB_0LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LG_0RE0RB_1RF0RE_1LG0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RG_0LE0LB_1LF0LE_1RG0LC_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_07 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE1RB_1LE1LA_1RC0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE1LB_1RE1RA_1LC0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_08 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RB_1LE1RA_0LA0RB_0RE1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0LB_1RE1LA_0RA0LB_0LE1RF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LF0RE_1RD1RG_1LA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RF0LE_1LD1LG_1RA0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_10 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RB_0LE0LG_---1LF_1RB0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LB_0RE0RG_---1RF_1LB0RD_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_11 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RF1LA_1LE0RC_1RB0LB_1RA0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LF1RA_1RE0LC_1LB0RB_1LA0LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_12 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LC1RD_---0LE_0LF1LE_1RA0RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RC1LD_---0RE_0RF1RE_1LA0LG_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_0LE0RB_1LG1LA_1RD---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_0RE0LB_1RG1RA_1LD---_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_14 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1RD_1LB0RE_1RF1RC_1LG1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---1LD_1RB0LE_1LF1LC_1RG1LG_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_15 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1LE0LD_0LA0RG_0RE0RA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_1RE0RD_0RA0LG_0LE0LA_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RB_1RF1RE_0RC---_1LG0RD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LB_1LF1LE_0LC---_1RG0LD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RA_---0LE_0RF1LF_1RG0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LA_---0RE_0LF1RF_1LG0RD_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5354_19 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD---_1LA0LA_0RF1RA_0LD0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0LD---_1RA0RA_0LF1LA_0RD0LD_1LF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_20 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RE1LA_1LC1LD_1RG1RF_0RA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LE1RA_1RC1RD_1LG1LF_0LA1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_21 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RA1LC_1RG0RF_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LA1RC_1LG0LF_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5354_22 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_0LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_0RG1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5354_23 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD0RB_0LE1RG_0RC1LF_0LE1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD0LB_0RE1LG_0LC1RF_0RE1RD_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5354_24 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD0RB_0LE1RG_0RC1LF_0RF1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD0LB_0RE1LG_0LC1RF_0LF1RD_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
