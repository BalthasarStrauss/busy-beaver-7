(* CTL7D_815.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 815) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_00 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_1LE0LD_1LF1LE_1RC---_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_1RE0RD_1RF1RE_1LC---_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_01 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD0RB_1LE1RA_1LF0LE_1LB0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD0LB_1RE1LA_1RF0RE_1RB0RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_02 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LC_0RE0RA_1LF---_0LB0LB_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RC_0LE0LA_1RF---_0RB0RB_0RG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_03 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LC_0RE0RA_1LF---_0LB0RG_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RC_0LE0LA_1RF---_0RB0LG_0RG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_04 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LC_1RE0RA_1LF---_0LB0LB_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RC_1LE0LA_1RF---_0RB0RB_0RG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_05 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LC_1RE0RA_1LF---_0LB0RG_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RC_1LE0LA_1RF---_0RB0LG_0RG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_06 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LC_1RE0RA_1LF---_1RG0LB_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RC_1LE0LA_1RF---_1LG0RB_0RG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_07 : ~halts (TM_from_str "1RB0RG_1RC1LC_0LD1LB_1LE1LC_1LF0LG_1RA---_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0RD1RB_1RE1RC_1RF0RG_1LA---_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_08 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LD_1LB0RD_1RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RD_1RB0LD_1LA0LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_09 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LD_1LB0RD_1RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RD_1RB0LD_1LA0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_10 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LD_1LB1LA_1RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RD_1RB1RA_1LA0LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_11 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LG_1LB0RB_1RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RG_1RB0LB_1LA0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_12 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RD_1LE0LD_1RF0LC_1RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0LD_1RE0RD_1LF0RC_1LA0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_815_13 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RF_1RF1LE_1RD1LB_0RA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0LF_1LF1RE_1LD1RB_0LA0RE_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_14 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD1RF_1LE0LE_1RB0LD_0LF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD1LF_1RE0RE_1LB0RD_0RF0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_15 : ~halts (TM_from_str "1RB0RG_1RC1LC_1RD0LB_1LB0RE_1LD1RF_---1RA_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1LD0RB_1RB0LE_1RD1LF_---1LA_0LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_16 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB1RC_1RE0LC_1LA0RF_1RA---_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0RB1LC_1LE0RC_1RA0LF_1LA---_0LD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_815_17 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD1LE_1RF0LE_1LC0RB_0RA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0RD1RE_1LF0RE_1RC0LB_0LA1LD_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_18 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RC_1LE0LB_1RF0RC_---1RA_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB1LC_1RE0RB_1LF0LC_---1LA_0LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_19 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_20 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RC_1LF1RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1LD0RF_1LE0LC_1RF1LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_21 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1LB_1RA0LC_1RF0LE_1RE0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1RB_1LA0RC_1LF0RE_1LE0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_22 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD---_1LB0RA_1RD1LF_1LG0LF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD---_1RB0LA_1LD1RF_1RG0RF_1RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_23 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD---_1LB0RA_1RD1LF_1LG0LF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD---_1RB0LA_1LD1RF_1RG0RF_1RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_815_24 : ~halts (TM_from_str "1RB0RG_1RC1LF_0LD---_0LE1LD_1RF0LB_1RA0LB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_0RD---_0RE1RD_1LF0RB_1LA0RB_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
