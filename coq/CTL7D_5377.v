(* CTL7D_5377.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5377) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_00 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA0LD_1LE0LG_0RB---_0LF1RC_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA0RD_1RE0RG_0LB---_0RF1LC_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5377_01 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE1RD_---0RB_1RF1LC_1RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE1LD_---0LB_1LF1RC_1LG1LA_1LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_0RA1LB_0RA1RE_---1RG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_0LA1RB_0LA1LE_---1LG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_03 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_0RA1LB_0RA1RE_---1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_0LA1RB_0LA1LE_---1LG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_04 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---0RG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---0LG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_05 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE1LF_0RA1RE_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE1RF_0LA1LE_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5377_06 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1LC_1RE0LC_1RA1RG_1LD1RF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD1RC_1LE0RC_1LA1LG_1RD1LF_0LA0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_07 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RB_1LE0LC_1RF0LD_0RG0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LB_1RE0RC_1LF0RD_0LG0LE_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_08 : ~halts (TM_from_str "1RB0RF_1RC0LF_0LD1LA_1LB1LE_0LD1LD_1LG1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0RD1RA_1RB1RE_0RD1RD_1RG1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD0LG_1LA1RE_0RC1LF_0RD1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD0RG_1RA1LE_0LC1RF_0LD1RC_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5377_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RE_1LF0LC_1RC0RG_1RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LE_1RF0RC_1LC0LG_1LA0RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_11 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LB1LB_0LG1LF_1RA0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RB1RB_0RG1RF_1LA0LD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_12 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LB1LB_0LG1LF_1RA1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RB1RB_0RG1RF_1LA1LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LB_0RF1LE_1LD0LC_---1RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RB_0LF1RE_1RD0RC_---1LA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_0RF1LC_1LD1LG_---1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RE_0LF1RC_1RD1RG_---1LA_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5377_15 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LF1LD_1RE1LE_1LC0LD_1LA---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RF1RD_1LE1RE_1RC0RD_1RA---_0LB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_16 : ~halts (TM_from_str "1RB0RG_0RC0LA_1LD1RB_0LE0RE_1RC1LF_1RD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1RD1LB_0RE0LE_1LC1RF_1LD0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_17 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RF_1LE---_1RB1LF_0LE0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LF_1RE---_1LB1RF_0RE0RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5377_18 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD0RB_1LD0LE_0LF0LA_0RA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD0LB_1RD0RE_0RF0RA_0LA1RC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5377_19 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1LD_1LB1RE_1LF0LG_1RA0LD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE1RD_1RB1LE_1RF0RG_1LA0RD_0LA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5377_20 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LE0LD_0LB0LG_1LF---_0RA1RF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RE0RD_0RB0RG_1RF---_0LA1LF_1LF1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5377_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1RB0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1LB0LE_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5377_22 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LB_0RA0LB_1LB0RF_0LC1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RB_0LA0RB_1RB0LF_0RC1LD_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_23 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RF0LD_0RE1LB_1LB0LC_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LF0RD_0LE1RB_1RB0RC_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5377_24 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RF1LD_1LE1RE_1LB0LB_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LF1RD_1RE1LE_1RB0RB_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
