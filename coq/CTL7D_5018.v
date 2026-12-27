(* CTL7D_5018.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5018) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5018_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RG_1LE0RA_0LG0LF_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD1LG_1RE0LA_0RG0RF_0RD1RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RB_1LE1LF_0RD1LD_0LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LB_1RE1RF_0LD1RD_0RA1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LC1RD_---1LA_1LA0LA_1LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RC1LD_---1RA_1RA0RA_1RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_03 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RE1RD_1RG0RC_1LF1LF_0LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LE1LD_1LG0LC_1RF1RF_0RA0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_04 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LE1RD_0RB1RC_1LA0LA_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1RE1LD_0LB1LC_1RA0RA_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_05 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD0LB_1RA1RE_1RC1RG_1LB1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD0RB_1LA1LE_1LC1LG_1RB1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_---1LD_1RE0LC_1RA0LF_0RD1LG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_---1RD_1LE0RC_1LA0RF_0LD1RG_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5018_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_0LE0LD_1RC0LG_1LG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_0RE0RD_1LC0RG_1RG---_1LB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE0RD_1RG1RC_1LF1LA_1RA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE0LD_1LG1LC_1RF1RA_1LA0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE1RD_0RF1RC_1LA0LA_0LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE1LD_0LF1LC_1RA0RA_0RA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5018_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD0LC_0LA0RF_0RB1LG_1LA---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD0RC_0RA0LF_0LB1RG_1RA---_0RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_11 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0LD_1LC1LG_1RF0LC_0RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE0RD_1RC1RG_1LF0RC_0LA0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA1LD_1RE1LF_1RG1RA_0LD1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LA1RD_1LE1RF_1LG1LA_0RD1RC_---0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1LA_1RD1LG_0RE1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1RA_1LD1RG_0LE1LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE0LD_0LE---_1LA0LB_1RG0RF_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE0RD_0RE---_1RA0RB_1LG0LF_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RG1RC_1LA0LA_1LD---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LG1LC_1RA0RA_1RD---_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_1RG1RC_1LA0LA_1RB---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_1LG1LC_1RA0RA_1LB---_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_1LE0RD_1LA0LB_0RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LF1RD_1RE0LD_1RA0RB_0LG1RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_18 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA0LD_1LE1LF_1RC1LE_1LB1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LA0RD_1RE1RF_1LC1RE_1RB1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_19 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD0LD_1LE0LG_1RF0LC_0RA0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LD0RD_1RE0RG_1LF0RC_0LA0LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_20 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RB0LD_1LA1RC_0LC1LF_1LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LB0RD_1RA1LC_0RC1RF_1RG0RD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_21 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_0RG1LC_1LF1LA_0RB1LD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---1RA_0LG1RC_1RF1RA_0LB1RD_1RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_22 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_0RG1LC_1LF1LA_0RB1LD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---1RA_0LG1RC_1RF1RA_0LB1RD_1RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_1LA0RF_1LG0RB_1RD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1LB_1RA0LF_1RG0LB_1LD0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5018_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_---1RA_1LF1LE_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_---1LA_1RF1RE_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
