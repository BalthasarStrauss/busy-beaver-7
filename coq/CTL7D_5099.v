(* CTL7D_5099.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5099) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0LE0LG_0RA1LB_1RE0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_0RE0RG_0LA1RB_1LE0RB_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LD_1LE0LF_1RB0LD_1LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RD_1RE0RF_1LB0RD_1RG1LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1RC_1RB1LE_1LB0LD_1RG0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1LC_1LB1RE_1RB0RD_1LG0LB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC0RD_1LA1RG_0RE0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC0LD_1RA1LG_0LE0RE_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE1RG_1LF0LG_0LB1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_1RE1LG_1RF0RG_0RB1RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG1LD_1LE0LF_1RB0LD_1LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG1RD_1RE0RF_1LB0RD_1RG1LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5099_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0RB_1LC0LF_1LF0LE_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0RE0LB_1RC0RF_1RF0RE_1LA0LG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1RE1LG_0LA0LG_1RA0RA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---0RD_1LE1RG_0RA0RG_1LA0LA_1RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC1LD_1RB1LB_1RA0RB_0LB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC1RD_1LB1RB_1LA0LB_0RB1LG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1RE0LB_0RA1LG_1LG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1LE0RB_0LA1RG_1RG---_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1RE0LB_0RA1RG_1LG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1LE0RB_0LA1LG_1RG---_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5099_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LB_1RE1LC_1RA1RC_1RE1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RD0RB_1LE1RC_1LA1LC_1LE1LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD1LB_0RA1RE_1LA0RD_---1RD_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LD1RB_0LA1LE_1RA0LD_---1LD_0RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_13 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA0LA_1RG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA0RA_1LG0LD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_14 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1LA_1RG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1RA_1LG0RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_15 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1LA_1RG1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1RA_1LG1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_16 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1LE_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1RE_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_17 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1LE_1RG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1RE_1LG0RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_18 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1LF1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1RF1LE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_19 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1RG---_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1LG---_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_20 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD0LC_0RE1LG_1RA0LC_1LD0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD0RC_0LE1RG_1LA0RC_1RD0LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_21 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA0RB_1RG0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA0LB_1LG0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_22 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA1RA_0RG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA1LA_0LG0RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_23 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LG0RD_1LA1LE_1LD0LD_0RC0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RG0LD_1RA1RE_1RD0RD_0LC0LB_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5099_24 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RE0LD_1RE1LG_0LA0LG_0RB---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LE0RD_1LE1RG_0RA0RG_0LB---_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
