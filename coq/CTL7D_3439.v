(* CTL7D_3439.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3439) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_00 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_1LE0LA_1RA0LF_1LC0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_1RE0RA_1LA0RF_1RC0RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_01 : ~halts (TM_from_str "1RB0RB_1LC0RF_---1LD_1RE1LB_1LF1LA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_---1RD_1LE1RB_1RF1RA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_02 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LG1LD_1LE0LC_1RF0LD_1RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RG1RD_1RE0RC_1LF0RD_1LA0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3439_03 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LE0RD_1RA1RC_1LF0LB_0LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RE0LD_1LA1LC_1RF0RB_0RG0RE_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_04 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_1LG1LE_---0LF_1RG0LD_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_1RG1RE_---0RF_1LG0RD_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB1LF_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB1RF_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_06 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LF1LD_0RE0LC_---1LB_1RA0LF_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RF1RD_0LE0RC_---1RB_1LA0RF_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_07 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RA_1LE0LD_0LF0LE_0RG1RA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LA_1RE0RD_0RF0RE_0LG1LA_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_08 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RA_1LC1LE_1LF---_0LG0RG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0LA_1RC1RE_1RF---_0RG0LG_1RC1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3439_09 : ~halts (TM_from_str "1RB0RB_1RC0RC_1LD0RG_1RF0LE_1LD0LC_0RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LC_1RD0LG_1LF0RE_1RD0RC_0LA0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_10 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3439_11 : ~halts (TM_from_str "1RB0RC_0LC0LG_1LF1RD_1LE0RA_1LB1LD_1RC---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1RF1LD_1RE0LA_1RB1RD_1LC---_0RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_12 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LG1RD_1LE0LE_1LA1LD_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_0RG1LD_1RE0RE_1RA1RD_1LG0LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_13 : ~halts (TM_from_str "1RB0RC_0RC0LE_0RD---_0LE1LD_1RF0LF_1RG1LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_0LD---_0RE1RD_1LF0RF_1LG1RB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_14 : ~halts (TM_from_str "1RB0RC_0RC1RB_1LD0RD_0LE0RG_1RF0LF_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1RD0LD_0RE0LG_1LF0RF_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_15 : ~halts (TM_from_str "1RB0RC_1LA---_1RF1LD_0LE1LD_1RF0LF_1RG1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LF1RD_0RE1RD_1LF0RF_1LG1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3439_16 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0RB_1LF0LE_1LG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LA1LD_1RE0LB_1RF0RE_1RG1LC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_17 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RC_1RE0LG_0RF0LE_1RG1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LC_1LE0RG_0LF0RE_1LG1LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_18 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0LD_1LC1LE_1LB0LG_1RC0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0RD_1RC1RE_1RB0RG_1LC0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_19 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LE1LD_1LC1LF_1RF1LA_1RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RE1RD_1RC1RF_1LF1RA_1LB0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_20 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1LG_1LF0LE_1RB0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1RG_1RF0RE_1LB0RB_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_21 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RG1LD_1LE1RD_0RF0LE_1LB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LG1RD_1RE1LD_0LF0RE_1RB0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_22 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LC1LD_1RE1LF_1RA0RE_1LC1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0RC1RD_1LE1RF_1LA0LE_1RC1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3439_23 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LB_0RE---_1LF1RA_0LG0LA_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RB_0LE---_1RF1LA_0RG0RA_0RB1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3439_24 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LD0LB_0RE0LB_1RF1RG_1RC1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0RD0RB_0LE0RB_1LF1LG_1LC1LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
