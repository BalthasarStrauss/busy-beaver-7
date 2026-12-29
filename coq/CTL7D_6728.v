(* CTL7D_6728.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6728) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6728_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0LA_1RE0LB_1LF0LG_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0LD0RA_1LE0RB_1RF0RG_1RA0RE_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1LC1RF_1LF0LE_1RC1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1RC1LF_1RF0RE_1LC1LG_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_0RD0LA_1LA0LD_0RF0LG_1LG0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0LD0RA_1RA0RD_0LF0RG_1RG0LC_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_0RD0RF_1LE1RD_0LA1RG_1LG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0LD0LF_1RE1LD_0RA1LG_1RG---_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA1LE_1LD1RC_1RG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA1RE_1RD1LC_1LG1LD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LC_1RA---_1LE1LF_0LD0LC_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RC_1LA---_1RE1RF_0RD0RC_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1RE---_1LF1LE_1LA1RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1LE---_1RF1RE_1RA1LF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_07 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1RG_1LE1RF_1LF1LE_0LA0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD1LG_1RE1LF_1RF1RE_0RA0LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_0LB1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_0RB1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RD_1LA1LF_1RC1LC_1RA---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LD_1RA1RF_1LC1RC_1LA---_0RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RD_1LA0RE_1LF1RG_1RD0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LD_1RA0LE_1RF1LG_1LD0RD_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LG_1LD1LA_---1RF_0LC0RC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RG_1RD1RA_---1LF_0RC0LC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LB1RD_1RE0LG_0LF0LD_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RB1LD_1LE0RG_0RF0RD_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0LB_1RE1LG_0LF0LD_1LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0RB_1LE1RG_0RF0RD_1RA1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RD_1RE0LG_0LF0LD_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LD_1LE0RG_0RF0RD_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6728_15 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1LC0RD_1RG1LF_1LE1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LE_1RC0LD_1LG1RF_1RE1RD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_16 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RB_1LA1RC_0LF0LB_1RG1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD1LB_1RA1LC_0RF0RB_1LG1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6728_17 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_1RA0LE_0LD0RF_1RC0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD1LA_1LA0RE_0RD0LF_1LC0LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6728_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD0RA_0LE1RG_1LA1LC_1LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD0LA_0RE1LG_1RA1RC_1RA0LA_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_19 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1LA_1LD1RE_0LA0RF_0RF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD1RA_1RD1LE_0RA0LF_0LF1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_20 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1LA_1RD1LE_0LA0RF_0RF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD1RA_1LD1RE_0RA0LF_0LF1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_21 : ~halts (TM_from_str "1RB0LE_1LC---_0RG0RD_1RE1RD_0LA1RF_1LA0RC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LG0LD_1LE1LD_0RA1LF_1RA0LC_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6728_22 : ~halts (TM_from_str "1RB0LE_1LC---_1RE1LD_1LC0RC_0RG0LF_1RC0LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LE1RD_1RC0LC_0LG0RF_1LC0RC_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_23 : ~halts (TM_from_str "1RB0LE_1LC0LC_1LD0LB_0RA1RG_1RE1RF_0RF1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1RD0RB_0LA1LG_1LE1LF_0LF1LC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6728_24 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
