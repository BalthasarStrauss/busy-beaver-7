(* CTL7D_3509.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3509) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_00 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LE1RB_0RC1RG_1LF0LF_1RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RE1LB_0LC1LG_1RF0RF_1LA0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3509_01 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE1RG_1RA1LE_0RC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE1LG_1LA1RE_0LC0RE_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LA---_0RA0LB_1LB0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RE0RD_1RA---_0LA0RB_1RB0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_0LE1LD_1RF0RA_1RA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_0RE1RD_1LF0LA_1LA0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1RE0LE_0RF1LB_1LG1RE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_---0RD_1LE0RE_0LF1RB_1RG1LE_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LC_0LE---_1LF1LE_1RA1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LD0RC_0RE---_1RF1RE_1LA1RG_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_06 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0LF_0RG1RE_1LF0RA_0LC1LC_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD0RF_0LG1LE_1RF0LA_0RC1RC_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_07 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1RA_1RE1LE_0RC0LF_0LG0LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD1LA_1LE1RE_0LC0RF_0RG0RF_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_0LE1LD_1RF0LG_1RA0RD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LA_0RE1RD_1LF0RG_1LA0LD_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RA_1LE0LE_1LB0LD_0RG---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LA_1RE0RE_1RB0RD_0LG---_0LC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_10 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RA_0RE---_1LF0RF_1LB0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LA_0LE---_1RF0LF_1RB0RG_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_11 : ~halts (TM_from_str "1RB0RF_1RC0LG_0LD0RE_1RA1LE_1LD0LB_0LD1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0RD0LE_1LA1RE_1RD0RB_0RD1LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_12 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1LC_---1LE_0LF1RF_1RG0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1RC_---1RE_0RF1LF_1LG0RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_13 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RB_---1LE_1RG1LF_0LE0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LB_---1RE_1LG1RF_0RE0LD_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3509_14 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LC0RD_0RE---_0LE1LF_1RA0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_0RC0LD_0LE---_0RE1RF_1LA0RG_0RF1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_15 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0RA_1LE1LE_1LB1LD_0LE0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0LA_1RE1RE_1RB1RD_0RE0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_16 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_17 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LC_1LA0LE_0LE1LC_1RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RC_1RA0RE_0RE1RC_1LA1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_18 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RG_0RA0LE_1LB0LC_1RG---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LG_0LA0RE_1RB0RC_1LG---_0LB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_19 : ~halts (TM_from_str "1RB0RG_0LC---_1LF0RD_1LE1RA_0LF0LE_1RF1LD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RF0LD_1RE1LA_0RF0RE_1LF1RD_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_20 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LF1RD_1LB---_0RA1LB_1RA0LC_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1RF1LD_1RB---_0LA1RB_1LA0RC_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_21 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LB_1RE1RA_0RF1RE_1LB1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LD1RB_1LE1LA_0LF1LE_1RB1RC_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_22 : ~halts (TM_from_str "1RB0RG_0LC1RC_0RD0LD_1LE1LF_0LF---_1LG0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_0LD0RD_1RE1RF_0RF---_1RG0RC_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_23 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3509_24 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_0RG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_0LG0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
