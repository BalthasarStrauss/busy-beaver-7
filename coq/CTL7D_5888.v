(* CTL7D_5888.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5888) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RF_0RF0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LF_0LF0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_01 : ~halts (TM_from_str "1RB0LF_1LC1LD_---1LA_1RE1RD_0RF0RD_1RG1LB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_---1RA_1LE1LD_0LF0LD_1LG1RB_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_0RE0RB_0RB0LG_1LE0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_0LE0LB_0LB0RG_1RE0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_1LA0LE_1RC1LE_0RA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_1RA0RE_1LC1RE_0LA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_04 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LD0LB_0RA0LE_1LG0RF_1RD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0RD0RB_0LA0RE_1RG0LF_1LD1RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5888_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE0RD_1RC1RD_---1LA_1LG0LA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE0LD_1LC1LD_---1RA_1RG0RA_0LC1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE0RD_1LE0RE_1LA0LC_0RG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0RE0LD_1RE0LE_1RA0RC_0LG1LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_07 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RE0LD_1LC0LC_0LF0RD_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0LE0RD_1RC0RC_0RF0LD_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_08 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RE_0LA1LD_0LF0RD_0RC1LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0RD1LE_0RA1RD_0RF0LD_0LC1RG_0RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5888_09 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE0RD_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5888_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RE_---0LE_0RA1LF_0LE0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LE_---0RE_0LA1RF_0RE0RG_0RE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1LE0RG_0RG1LA_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1RE0LG_0LG1RA_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RG_0RB1LE_---1LC_1RA0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LG_0LB1RE_---1RC_1LA0RC_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_13 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0LE_1RE0RD_1LC1RA_1LG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0RE_1LE0LD_1RC1LA_1RG0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0LE_0LA1LD_0RB1LF_1RG1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0RE_0RA1RD_0LB1RF_1LG1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RA1LE_0LG1LC_0RA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LA1RE_0RG1RC_0LA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RA1LE_0LG1LC_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LA1RE_0RG1RC_0LA1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RF1LE_0LG1LC_0RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LF1RE_0RG1RC_0LA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LA_1LG0RE_1LA0RE_---1LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0RA_1RG0LE_1RA0LE_---1RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_19 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RF0LD_0RE1LA_1RC1RE_1LD---_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LF0RD_0LE1RA_1LC1LE_1RD---_0LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_20 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1RC_1RE0LF_1LF---_0RC1LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LD1LC_1LE0RF_1RF---_0LC1RA_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_21 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA1LD_0RB0LA_1RF0LF_1RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA1RD_0LB0RA_1LF0RF_1LB1LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_22 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF0LD_0RE1LA_1RC1RE_1LD---_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LF0RD_0LE1RA_1LC1LE_1RD---_0LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_23 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LG1LD_0RB0LE_0LF1LE_1RD0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1RG1RD_0LB0RE_0RF1RE_1LD0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5888_24 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RD1LC_---0LE_0RF1RA_1LF0RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1LD1RC_---0RE_0LF1LA_1RF0LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
