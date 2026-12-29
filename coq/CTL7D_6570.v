(* CTL7D_6570.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6570) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6570_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RF_1RA1LE_0LB1LD_1RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LF_1LA1RE_0RB1RD_1LA1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_01 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RD_1LE0RC_0LA1LF_1LB---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD0LD_1RE0LC_0RA1RF_1RB---_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE1RE_0LA0RF_0LC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE1LE_0RA0LF_0RC---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE1RE_0LA0RF_1LE0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE1LE_0RA0LF_1RE0RG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_04 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB0RE_---1LB_0RD1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB0LE_---1RB_0LD1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0LF_1RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0RF_1LE1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1RG_0RA0LE_0LC1LE_1LA1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD1LG_0LA0RE_0RC1RE_1RA1RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_07 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RA_1LE1RF_0LA0LC_0LA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LA_1RE1LF_0RA0RC_0RA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LE_0LE---_0LA1RE_1LA1LF_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RE_0RE---_0RA1LE_1RA1RF_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0LE_0RF1LE_1LB0RA_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0RE_0LF1RE_1RB0LA_1RC0LG_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6570_10 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LE1RE_0RF1LB_0RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1RE1LE_0LF1RB_0LA0RE_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6570_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA0LC_1LF0RB_0LB0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA0RC_1RF0LB_0RB0LC_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_12 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RE_1LC0LA_1RF0LF_1LE0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LE_1RC0RA_1LF0RF_1RE0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6570_13 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1LF_1LE0LE_0RF0LD_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1RF_1RE0RE_0LF0RD_1LF1LG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6570_14 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA0LE_1LG1LF_0LC---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RG_1LA0RE_1RG1RF_0RC---_0RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_15 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RE_1LA0LB_1RF---_1RB1RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LE_1RA0RB_1LF---_1LB1LG_0LC1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_16 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LB_0RA1LB_0RF0RG_1RC0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RB_0LA1RB_0LF0LG_1LC0LC_---0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_17 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LC_0RE0LA_1RA---_1RG0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD1RC_0LE0RA_1LA---_1LG0LA_1LD0RG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RD0LD_0LE1LB_1LB0RF_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LD0RD_0RE1RB_1RB0LF_1LG0LA_0LD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_19 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD1RE_0RG0LA_1LF1LA_0LB0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD1LE_0LG0RA_1RF1RA_0RB0RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_20 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0RG_1LF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0LG_1RF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_21 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RA_1LB0RF_0LD1LG_0LB---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1LA_1RB0LF_0RD1RG_0RB---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_22 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LD_1LC0LF_1RG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RD_1RC0RF_1LG0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_23 : ~halts (TM_from_str "1RB0RC_1LA0RF_---1RD_0LE0LG_0RB1RF_1LG1RB_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_---1LD_0RE0RG_0LB1LF_1RG1LB_1RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6570_24 : ~halts (TM_from_str "1RB0RC_1LA1LF_1RD0LD_1LC0LE_1RB0RF_1RG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RF_1LD0RD_1RC0RE_1LB0LF_1LG1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
