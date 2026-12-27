(* CTL7D_5034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5034) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_00 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD---_0LE1RG_1LG0RF_1LD1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD---_0RE1LG_1RG0LF_1RD1RD_1LA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5034_01 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD1RB_1LE0RC_0LF0RG_0LB---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_0LD1LB_1RE0LC_0RF0LG_0RB---_1LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_0RD0LF_1RE---_1LF1RG_0LC0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_0LD0RF_1LE---_1RF1LG_0RC0RE_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5034_03 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LE_1RE0LF_1RA1RD_---0LA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RE_1LE0RF_1LA1LD_---0RA_1LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_04 : ~halts (TM_from_str "1RB0RG_1LB1RC_---0LD_1RF0LE_1LD1LE_1LA1RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_---0RD_1LF0RE_1RD1RE_1RA1LF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_05 : ~halts (TM_from_str "1RB0RG_1LB1RC_---0RD_1RE0LG_1LF1LG_1RD0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_---0LD_1LE0RG_1RF1RG_1LD0RE_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_06 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1LD_1LE1LC_1RF0LE_0RA1RF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RD1RD_1RE1RC_1LF0RE_0LA1LF_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_07 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LC_1RE0LA_0LF1RF_1RE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0RC_1LE0RA_0RF1LF_1LE0LA_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_08 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LC_1RE0LA_0LF1RF_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0RC_1LE0RA_0RF1LF_1LE0LG_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LC_1RE0RB_1LG1RF_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0RC_1LE0LB_1RG1LF_0LA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_10 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LC_1LD1LB_1LF0RF_1RA---_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RC_1RD1RB_1RF0LF_1LA---_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_11 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_1LC0LC_1RF0RC_1LD1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_1RC0RC_1LF0LC_1RD1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD1LB_1RE0LE_0LG1RA_1LB0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LD1RB_1LE0RE_0RG1LA_1RB0LC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_13 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_14 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE0LD_1RC0LC_1LF1LD_1RA---_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE0RD_1LC0RC_1RF1RD_1LA---_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_1RE---_1LF0LF_1LC1LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_1LE---_1RF0RF_1RC1RE_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_0RE0LC_1LB1RF_1RB0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_0LE0RC_1RB1LF_1LB0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1RD_---1LE_1LA1LB_0LE0LC_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF1LD_---1RE_1RA1RB_0RE0RC_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_18 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD0RB_0LE0LD_0RF1LC_1RF0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD0LB_0RE0RD_0LF1RC_1LF0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5034_19 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA1LA_1RC1LE_0RF---_1LG1RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LA1RA_1LC1RE_0LF---_1RG1LD_0LC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_20 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE0LC_1RC0RA_1RG---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RC_1LE0RC_1LC0LA_1LG---_1RE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5034_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LB_1RC0RA_1RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RB_1LC0LA_1LG---_1RE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_23 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF1LD_1LE0LB_1LA0RD_0LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LF1RD_1RE0RB_1RA0LD_0RD1LA_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5034_24 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
