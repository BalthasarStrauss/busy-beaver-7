(* CTL7D_6435.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6435) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RA1LB_0RF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_1LA1RB_0LF1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RG_1LE0RD_1LF0LG_0LE1RE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LG_1RE0LD_1RF0RG_0RE1LE_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_02 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LB0RD_1RC---_1LF1LG_0LG1LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RB0LD_1LC---_1RF1RG_0RG1RA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_03 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD1LG_0RE---_0RF0RE_1RA1LB_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD1RG_0LE---_0LF0LE_1LA1RB_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_---0LG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_---0RG_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6435_05 : ~halts (TM_from_str "1RB0RF_0LC1LB_---0RD_0RE1RG_0LF1RA_1LG1RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_---0LD_0LE1LG_0RF1LA_1RG1LD_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_06 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LD_1RB0LG_---0RA_1RA0RG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RD_1LB0RG_---0LA_1LA0LG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_07 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LE0RA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RE0LA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_08 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1LA0LC_0LF1RA_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_1RA0RC_0RF1LA_1LE0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LD_1LE0LC_1LF0RG_1RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RD_1RE0RC_1RF0LG_1LA1LF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6435_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LC_0RA1LE_1RC0RC_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RC_0LA1RE_1LC0LC_1LA1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_11 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD---_0RE0RB_1RF1LC_1LA1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD---_0LE0LB_1LF1RC_1RA1RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_12 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LC0LD_0LD1RE_1RF0RA_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RC0RD_0RD1LE_1LF0LA_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6435_13 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD1LG_1LE1RE_0LE1RF_1RC---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD1RG_1RE1LE_0RE1LF_1LC---_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1RD_1RE1RC_1LF1LE_0RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD1LD_1LE1LC_1RF1RE_0LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_15 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RF_0RE1LE_1LD0LF_0RB1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LF_0LE1RE_1RD0RF_0LB1LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_16 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LC_0RE1LC_---0RA_0RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0RC_0LE1RC_---0LA_0LG1LF_1LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_17 : ~halts (TM_from_str "1RB1LB_0RC1LA_0RD0RD_0RE1RG_1LF0LA_0LE---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_0LD0LD_0LE1LG_1RF0RA_0RE---_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_18 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_0LE---_0RE1RF_1LG1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_0RE---_0LE1LF_1RG1LB_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_19 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LG0LD_1LA1LD_1RF1LC_---1RA_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RG0RD_1RA1RD_1LF1RC_---1LA_0LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_20 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_0RG0LE_1LA1LF_0LC---_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_0LG0RE_1RA1RF_0RC---_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_21 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_0RB0RE_0LC1LF_0LG---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LB_0LB0LE_0RC1RF_0RG---_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_22 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RD0LB_1RD0RA_1LF1RF_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0LD0RB_1LD0LA_1RF1LF_1RG0LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6435_24 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB1LA_0LE0RB_0LG0LF_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB1RA_0RE0LB_0RG0RF_1LC---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
