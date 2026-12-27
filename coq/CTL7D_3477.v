(* CTL7D_3477.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3477) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD---_1LD0RA_1LA0LF_1RG0LE_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD---_1RD0LA_1RA0RF_1LG0RE_1RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3477_01 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RG_1RB1LE_0LF0LE_0RD1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LG_1LB1RE_0RF0RE_0LD1RD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_02 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LE1LA_1LC1RA_0RD0LC_0RG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RE1RA_1RC1LA_0LD0RC_0LG1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_03 : ~halts (TM_from_str "1RB0RF_0LC1LA_1LE1RD_1RC1RE_1RA0LB_1RG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_1RE1LD_1LC1LE_1LA0RB_1LG0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_04 : ~halts (TM_from_str "1RB0RF_0LC1RA_0RB1LD_0RD1LE_1LA1LF_1LC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0LB1RD_0LD1RE_1RA1RF_1RC0RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_05 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RG1RD_1LE---_1LF0LF_1RA0LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LG1LD_1RE---_1RF0RF_1LA0RE_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD0LD_1RE1LC_0RF1RG_1LF1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD0RD_1LE1RC_0LF1LG_1RF1LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_07 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LD_1LE1RA_1RC0LC_0RE1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RD_1RE1LA_1LC0RC_0LE1LG_1RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_08 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1RC_1RE0LD_1LF1RG_1LD1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD1LC_1LE0RD_1RF1LG_1RD1RF_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RG_0LE1LF_0LF1RC_1RA0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LG_0RE1RF_0RF1LC_1LA0RE_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_10 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD0LC_1LE1RA_1LC1LE_1RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1LD0RC_1RE1LA_1RC1RE_1LG0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_11 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LD_1LC1LE_1RA0LE_0RG---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0RD_1RC1RE_1LA0RE_0LG---_0RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_12 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1LA_1LE0LE_1RA1LD_---1RA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1RA_1RE0RE_1LA1RD_---1LA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_13 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RA1LD_1LC0LE_0LD0LG_1RC1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LA1RD_1RC0RE_0RD0RG_1LC1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3477_14 : ~halts (TM_from_str "1RB0RF_1LC---_0RG1LD_1LE1RA_0RF0LC_0RD0LB_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG1RD_1RE1LA_0LF0RC_0LD0RB_1RB1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_15 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1RD_1LE1LD_1RA0LB_1RG1LE_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1LD_1RE1RD_1LA0RB_1LG1RE_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_16 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE1RC_1RB0LD_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD0RC_1RE1LC_1LB0RD_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG1LD_1LE0RF_1RB1RF_0RC0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG1RD_1RE0LF_1LB1LF_0LC0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE0RG_0LF1RB_1LD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE0LG_0RF1LB_1RD1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_19 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LB_1RA0LE_1LC1LG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RB_1LA0RE_1RC1RG_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3477_20 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1RE1RG_1LF0RF_1RA0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD0RC_1LE1LG_1RF0LF_1LA0RB_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_21 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE1RB_0LB1LB_1LE1RA_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE1LB_0RB1RB_1RE1LA_1LG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_22 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LE1LD_0LB0LD_0RA---_1LD0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RE1RD_0RB0RD_0LA---_1RD0LG_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_23 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LD0LC_0LE1RB_1RE0RF_0RB1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RD0RC_0RE1LB_1LE0LF_0LB1LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3477_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1RG_1LA1LG_1RA1RE_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1LG_1RA1RG_1LA1LE_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
