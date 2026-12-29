(* CTL7D_6198.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6198) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6198_00 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD1LG_1LE0RF_0LE1RF_1RC---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD1RG_1RE0LF_0RE1LF_1LC---_1RB1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_01 : ~halts (TM_from_str "1RB1LB_0RC0RG_0RD1LF_1LE---_0LE1RA_1LF0RE_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_0LD1RF_1RE---_0RE1LA_1RF0LE_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_02 : ~halts (TM_from_str "1RB1LB_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1RD0LC_0LB0RE_1RF---_1RA0RG_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_03 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LF1LD_1LE0RB_1RA0LG_0RF1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0RF1RD_1RE0LB_1LA0RG_0LF1LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_04 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0LG_0RE0RB_1RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0RG_0LE0LB_1LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_05 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_0RB0LE_1LA1LF_1RF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_0LB0RE_1RA1RF_1LF1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_06 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RG_0RG0LE_1LA1LF_0LC---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LG_0LG0RE_1RA1RF_0RC---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_07 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1LE1LD_0RC0LA_1RC1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LF_1RE1RD_0LC0RA_1LC1LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_08 : ~halts (TM_from_str "1RB1LD_1LC0RC_0LE0RA_0LB---_1LF0RG_1LA0RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0RE0LA_0RB---_1RF0LG_1RA0LG_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_09 : ~halts (TM_from_str "1RB1LE_0LC1LB_---1LD_0RA1RG_1LF1RB_1RG0LF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RB_---1RD_0LA1LG_1RF1LB_1LG0RF_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_10 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0RC_1LA---_1LF0LA_0LG0RB_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0LC_1RA---_1RF0RA_0RG0LB_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_11 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0RB_0LD1RA_0RF0RE_1RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0LB_0RD1LA_0LF0LE_1LG0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_12 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_13 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1RE1LC_1RA0LF_0LA1LG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_---1RD_1LE1RC_1LA0RF_0RA1RG_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_14 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RE_0LD1RE_1RF---_0RG0RF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LE_0RD1LE_1LF---_0LG0LF_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_15 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1RG0RF_0RB0RE_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1LG0LF_0LB0LE_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_16 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1LE---_0LF0LG_0RF0RA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1RE---_0RF0RG_0LF0LA_0RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_17 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LE_1LB---_1LG1LA_0RG1RF_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RE_1RB---_1RG1RA_0LG1LF_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_18 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD0LE_1LE1RB_1LA0LG_1RA1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD0RE_1RE1LB_1RA0RG_1LA1RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0RE0LA_0RB---_1RA0LF_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_0LE0RA_0LB---_1LA0RF_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_20 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_---1LE_1RB0RF_0LD0LA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_---1RE_1LB0LF_0RD0RA_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_21 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_1RD0RA_0RD0LF_0LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RE_1LD0LA_0LD0RF_0RG0RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6198_22 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RA1LD_0LE0RF_0RF1LG_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1LA1RD_0RE0LF_0LF1RG_0LA1LF_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_23 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1RE1LE_0RA1LF_0RG0LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1LE1RE_0LA1RF_0LG0RF_1LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6198_24 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA---_1LG0LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LE0RD_0LE1RF_0LA---_1RG0RC_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
