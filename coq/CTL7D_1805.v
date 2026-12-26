(* CTL7D_1805.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1805) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_00 : ~halts (TM_from_str "1RB0LB_1LC1LA_0LD0RD_1RE0LB_0RF---_1RG0RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0RD0LD_1LE0RB_0LF---_1LG0LC_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LD0LC_1RE1LF_1RA0RB_0LG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RD0RC_1LE1RF_1LA0LB_0RG0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RE1LD_1LE0LC_1RB1LG_1RD0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LE1RD_1RE0RC_1LB1RG_1LD0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_0LE0RA_1LA0LB_0RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_0RE0LA_1RA0RB_0LD0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_04 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LA_1RE---_0RF0RD_1LG1RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RA_1LE---_0LF0LD_1RG1LB_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_05 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1RE1LB_1RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1LE1RB_1LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_06 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RE_1LA1RE_0RC1LF_---0LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LE_1RA1LE_0LC1RF_---0RG_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD---_1LE0RA_1LF0RB_0RG0LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD---_1RE0LA_1RF0LB_0LG0RA_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_08 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LC_1RB1LA_0RF0LD_0RD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0RC_1LB1RA_0LF0RD_0LD1LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_09 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD1RA_1RE0RA_0LF0RG_1LC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1LD1LA_1LE0LA_0RF0LG_1RC1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_10 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD---_1LE1RG_1LF0LF_1RG0LE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD---_1RE1LG_1RF0RF_1LG0RE_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_11 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD1LA_1LE0RF_1LF---_0RA1RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_0LD1RA_1RE0LF_1RF---_0LA1LG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_12 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_13 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD1RF_1RE0LE_1RB0LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD1LF_1LE0RE_1LB0RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1805_14 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD0RA_1LE0RA_0LF0LE_1LA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD0LA_1RE0LA_0RF0RE_1RA1RE_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_15 : ~halts (TM_from_str "1RB0LC_0LB0RC_1RD0LF_0RE1RA_1RF0RG_1LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB0LC_1LD0RF_0LE1LA_1LF0LG_1RC0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1805_16 : ~halts (TM_from_str "1RB0LC_0LC---_1RE0RD_1LE1RC_1LF0RG_1RD0LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1LE0LD_1RE1LC_1RF0LG_1LD0RA_1RD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_17 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LF1LD_0LE---_1RF0RB_1LA0RA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_0RF1RD_0RE---_1LF0LB_1RA0LA_0LA1LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1805_18 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_1RG1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_1LG1LC_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1805_19 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LG1LD_0LE0RA_1RF---_0RB1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RG1RD_0RE0LA_1LF---_0LB1LE_1LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_20 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1LG1LF_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1RG1RF_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_21 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_1RE1LA_1LF0LF_0LC0RG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_1LE1RA_1RF0RF_0RC0LG_0RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1805_23 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA1LC_0RE1RA_0LG---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA1RC_0LE1LA_0RG---_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1805_24 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1RE_0LA0LD_1RA1RG_0RD0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1LE_0RA0RD_1LA1LG_0LD0RE_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
