(* CTL7D_3780.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3780) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LF_1LB1RC_0LE1LC_1LG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RF_1RB1LC_0RE1RC_1RG0LB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LG_1RE1LA_1LF1RE_1LC1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RG_1LE1RA_1RF1LE_1RC1RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3780_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RG_0LE1LA_0RA1LE_1RC0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD0LG_0RE1RA_0LA1RE_1LC0RE_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LE_1LC---_0RA0LF_1LG0LC_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1RE_1RC---_0LA0RF_1RG0RC_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_04 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_05 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1LF_0RE0LG_1LA1RD_1RD0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD1RF_0LE0RG_1RA1LD_1LD0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_06 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_1LE0RF_0LG1RA_0LA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_1RE0LF_0RG1LA_0RA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_07 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD0LA_0LE0RB_1LF---_1LA1LD_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD0RA_0RE0LB_1RF---_1RA1RD_0RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3780_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RE_0LE1LG_1LG1LA_---0RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0LE_0RE1RG_1RG1RA_---0LB_1LB1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3780_09 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RG_1RE1LA_0LA1LF_1LE0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LG_1LE1RA_0RA1RF_1RE0LD_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_10 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1LA_1LE0RB_1RD1LE_1RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD1RA_1RE0LB_1LD1RE_1LB0RG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_11 : ~halts (TM_from_str "1RB0LF_1LC---_0RG1RD_1RF1LE_0RA0LD_1LD1RC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LG1LD_1LF1RE_0LA0RD_1RD1LC_0LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_12 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RD0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LD0RA_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_13 : ~halts (TM_from_str "1RB0LF_1LC0LA_---0RD_1RF0LE_1LD0LB_1RG0RD_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_---0LD_1LF0RE_1RD0RB_1LG0LD_1RE1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_14 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RD0LD_1RE1LG_0LF0RA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LD0RD_1LE1RG_0RF0LA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_15 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD1RD_0RB1RE_1LF0RC_1RD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD1LD_0LB1LE_1RF0LC_1LD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_16 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RF0LD_1LE0LA_0LC0LE_1RF1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LF0RD_1RE0RA_0RC0RE_1LF1RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3780_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA0LD_0LE0RE_1LC1LG_0RC---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA0RD_0RE0LE_1RC1RG_0LC---_1RD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_1RE0LA_0LE0RA_1RG1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_1LE0RA_0RE0LA_1LG1RG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LC1LA_1RA0RE_0RD0RB_0LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RC1RA_1LA0LE_0LD0LB_0RG---_0RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD0LC_1LA0LG_1LF1RE_1RB1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LD0RC_1RA0RG_1RF1LE_1LB1RD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LG_0RA0LB_1RE---_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RG_0LA0RB_1LE---_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LG_0RA0LB_1RE1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RG_0LA0RB_1LE1RE_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0LD_0RE1LF_1RA0LC_1RD0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RF0RD_0LE1RF_1LA0RC_1LD0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3780_24 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1LD_1LE0RG_1LA1LE_1LG0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---1RD_1RE0LG_1RA1RE_1RG0RB_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
