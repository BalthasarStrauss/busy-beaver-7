(* CTL7D_5223.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5223) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1LE0LB_1RC0LA_---0LC_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1RE0RB_1LC0RA_---0RC_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0RB_1LE0LA_1RG1RA_0LC1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0LB_1RE0RA_1LG1LA_0RC1LE_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RA_---1RE_0LG0LF_1RE1LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LA_---1LE_0RG0RF_1LE1RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_03 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LA_1LA0LC_0RG1RF_---1RE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1RA_1RA0RC_0LG1LF_---1LE_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_04 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD1RD_1LA1RF_1LD0LD_0RG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD1LD_1RA1LF_1RD0RD_0LG1RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_05 : ~halts (TM_from_str "1RB1LE_0LC0LE_1LA0RD_1LE0RF_1LB1RD_0RG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_1RA0LD_1RE0LF_1RB1LD_0LG0LE_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RE_0LA0LG_0LF1RB_1LC0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LE_0RA0RG_0RF1LB_1RC0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_0RD0RE_1LE---_1LA0RF_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_0LD0LE_1RE---_1RA0LF_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RA_1LA1RG_0LA0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LA_1RA1LG_0RA0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5223_09 : ~halts (TM_from_str "1RB1LE_1LC0LE_0RD0LB_---0RE_1RF0RF_0LA1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_0LD0RB_---0LE_1LF0LF_0RA1LG_0LF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1RB0LE_1RF1LB_0RG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1LB0RE_1LF1RB_0LG0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_11 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0LB_0LB0RE_0RC0LG_1LB1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1LD0RB_0RB0LE_0LC0RG_1RB1RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_12 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD---_1LA0RE_1LF0RF_1LG1LC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD---_1RA0LE_1RF0LF_1RG1RC_0RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RG_1RA0LA_0LD1LF_1RE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LG_1LA0RA_0RD1RF_1LE0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5223_14 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LA_0LE0LG_1RA0LF_1LB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LB_0LD1RA_0RE0RG_1LA0RF_1RB0RD_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_15 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE0LD_0LB---_1LA0RE_0LG0LF_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE0RD_0RB---_1RA0LE_0RG0RF_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5223_16 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RE1LA_0LE0RD_1RA0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LE1RA_0RE0LD_1LA0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5223_17 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RA1RD_0LE1RB_1LA0LF_1LD---_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_0LA1LD_0RE1LB_1RA0RF_1RD---_1RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_18 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LC1LA_1RE0LG_1RC0RE_1LD1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_0RC1RA_1LE0RG_1LC0LE_1RD1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_19 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD---_1RE0RG_1LB1LA_0LG1RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD---_1LE0LG_1RB1RA_0RG1LG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_20 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RG1RD_0RB0LE_1LC1LA_---1LE_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LG1LD_0LB0RE_1RC1RA_---1RE_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_21 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RG1RD_1RE0LE_1LC1LA_---1LE_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LG1LD_1LE0RE_1RC1RA_---1RE_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_22 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RE0LD_1RC1RA_1LA0RD_1RE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LE0RD_1LC1LA_1RA0LD_1LE0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5223_23 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE1LD_1RC0LE_0LD1LA_0LG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE1RD_1LC0RE_0RD1RA_0RG1LB_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5223_24 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
