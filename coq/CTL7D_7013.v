(* CTL7D_7013.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7013) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LC_1LA1RE_1LE1RA_1RB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD0RC_1RA1LE_1RE1LA_1LB1RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7013_01 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LF_0RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RF_0LD0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_02 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RC_1RA1LE_1LF1RE_0LA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LC_1LA1RE_1RF1LE_0RA0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7013_03 : ~halts (TM_from_str "1RB0RE_1RC1LC_0RD0LA_1LE1RF_0LF---_0RA0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_0LD0RA_1RE1LF_0RF---_0LA0RG_0RF1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_04 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RF1LD_1LE1LA_1LB---_1RG0LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LF1RD_1RE1RA_1RB---_1LG0RE_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_05 : ~halts (TM_from_str "1RB0RF_1LC---_0RG1RD_1RF0LE_0LF1LE_0RG1LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG1LD_1LF0RE_0RF1RE_0LG1RE_1LA1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7013_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_1RF0RE_0RC---_0RA1LA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD0RB_1LF0LE_0LC---_0LA1RA_0RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_07 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0LD_0LE0RE_1LF0LG_1RB1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD0RD_0RE0LE_1RF0RG_1LB1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LG_1RA1LE_0LC1LE_1RB---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RG_1LA1RE_0RC1RE_1LB---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7013_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RD_1LE---_0LC1LA_0RE0LE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD0LD_1RE---_0RC1RA_0LE0RE_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_10 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_1LE0LF_1RD---_1LB0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LG1RD_1RE0RF_1LD---_1RB0RF_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RG0RD_1LC1LE_1LF1LF_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LG0LD_1RC1RE_1RF1RF_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7013_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LG_1LE1RF_0LB1LE_---1RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1RG_1RE1LF_0RB1RE_---1LA_0LB1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_13 : ~halts (TM_from_str "1RB1LC_0LC1LG_1RD0LB_1LA0RE_0RE1RF_0RD---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RG_1LD0RB_1RA0LE_0LE1LF_0LD---_1LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_14 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA0LE_1LC0RF_---1RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA0RE_1RC0LF_---1LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_15 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD1RG_1LA1LF_0LF0RE_1RA---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD1LG_1RA1RF_0RF0LE_1LA---_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_16 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LE_1RE0LA_1RF1RD_0RA1RG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD1RE_1LE0RA_1LF1LD_0LA1LG_0LD0LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_17 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LC0RD_---0RE_0RF0LF_1LF0LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1RC0LD_---0LE_0LF0RF_1RF0RG_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_18 : ~halts (TM_from_str "1RB1LC_1RC1RB_0RD0LF_1LE1RB_1LE1LA_---0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_0LD0RF_1RE1LB_1RE1RA_---0RG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7013_19 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RB0RE_1RF0RC_1LF0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_0LB0LE_1LF0LC_1RF0LG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_20 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LE_0LA1LE_1RG1RC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RE_0RA1RE_1LG1LC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7013_21 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1LC_1RE1RB_1LA0LE_0RG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1RC_1LE1LB_1RA0RE_0LG0RE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_22 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_0LE0RE_1RF0RA_1RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_0RE0LE_1LF0LA_1LD0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RC_1LE0RB_0LF0LD_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LC_1RE0LB_0RF0RD_1RG0LE_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7013_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LB_1RG1LF_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RB_1LG1RF_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
