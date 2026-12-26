(* CTL7D_1333.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1333) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_00 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LC0RD_1LF1LE_0LD1LF_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RC0LD_1RF1RE_0RD1RF_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_01 : ~halts (TM_from_str "1RB0RC_1LA---_1RD0LC_0RE0RC_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LD0RC_0LE0LC_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_02 : ~halts (TM_from_str "1RB0RC_1LA0LA_1RF1LD_1LE0LG_0LB---_0RD0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RA_1LF1RD_1RE0RG_0RB---_0LD0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_03 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RF0RB_1LE0LE_1RF0LD_0RG0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LF0LB_1RE0RE_1LF0RD_0LG0LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LD_1RA1RE_0RG1LF_0LA1LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RD_1LA1LE_0LG1RF_0RA1RE_1RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_05 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD0LB_1RF0RE_1RA---_1RA0RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD0RB_1LF0LE_1LA---_1LA0LG_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_06 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RG0LD_1RE1LD_0RB0LE_1LB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LG0RD_1LE1RD_0LB0RE_1RB1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LF1LD_1LE0LA_1RD0LB_1LA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RF1RD_1RE0RA_1LD0RB_1RA1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RD1RA_1LE0LE_0LF1LD_1RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LD1LA_1RE0RE_0RF1RD_1LB0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1RA_1LE0LB_1LF1LC_0RA---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1LA_1RE0RB_1RF1RC_0LA---_0LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE1LD_1RA0LD_0RF1RD_1RA1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LE1RD_1LA0RD_0LF1LD_1LA1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_11 : ~halts (TM_from_str "1RB0RC_1LC1LC_1RF0LD_1LE---_0LC0LG_0RA1LF_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RC_1LF0RD_1RE---_0RC0RG_0LA1RF_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_12 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LC0LF_1LG0RD_1RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA1RD_0RC0RF_1RG0LD_1LC0RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_13 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RB0LD_0LB1RF_1LG0RD_0RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LB0RD_0RB1LF_1RG0LD_0LA0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_14 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LE0LD_1LA0RB_1RD0LF_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1RE0RD_1RA0LB_1LD0RF_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_15 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RG1LD_0RE0LC_---0LF_1RA0LA_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LG1RD_0LE0RC_---0RF_1LA0RA_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_16 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RD1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_17 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1RE1LE_1RB0LD_---1LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1LE1RE_1LB0RD_---1RG_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_18 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RC_0LF0LE_1RA1LE_---0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD1LC_0RF0RE_1LA1RE_---0RG_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_19 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1LE_1LB0LC_1LC1RF_1RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1RE_1RB0RC_1RC1LF_1LG0LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1333_20 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RG_1RF1LE_0LF0LC_1LD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LD_0RD0LG_1LF1RE_0RF0RC_1RD1LA_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_21 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LD1RC_1RB0LE_1LC1LF_1LG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1RD1LC_1LB0RE_1RC1RF_1RG1RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_22 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE0LD_1RA1RB_0RG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0RD1RC_1LE0RD_1LA1LB_0LG1RE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1333_23 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RF_1LE1RA_0LF0LB_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD1LF_1RE1LA_0RF0RB_0LG0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1333_24 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1LA_1LE1LE_0LA1LF_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1RA_1RE1RE_0RA1RF_0LB0RG_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
