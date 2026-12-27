(* CTL7D_4830.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4830) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD1RC_1LF0LE_1LG1RD_1RB0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD1LC_1RF0RE_1RG1LD_1LB0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1RE0LF_0LE0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1LE0RF_0RE0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_---1LD_1RD0LE_0RD0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---1RD_1LD0RE_0LD0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RC0LD_1RD0RE_1RA0RB_---0LG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0LC0RD_1LD0LE_1LA0LB_---0RG_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RC0LD_1RD0RE_1RA0RB_---0LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0LC0RD_1LD0LE_1LA0LB_---0RG_1RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_05 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LG0LD_1LA1LD_0RA1RE_1RC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1RG0RD_1RA1RD_0LA1LE_1LC0RC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4830_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_---1LD_0RE1LG_1LA0LF_0LD1RG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_---1RD_0LE1RG_1RA0RF_0RD1LG_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_07 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_0LE0LD_0RF1LG_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_0RE0RD_0LF1RG_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_08 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0RG1RC_1LA0RA_0LC---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0LG1LC_1RA0LA_0RC---_0LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LC0LA_0RB0RF_0LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LE1RD_1RC0RA_0LB0LF_0RG0RC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA1RE_1RC0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RD_0LA1LE_1LC0RC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4830_11 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0LC_1RE0RA_1RF1RD_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0RC_1LE0LA_1LF1LD_0RA1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_12 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LC_1RE0RB_0LA0RE_0LB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD0RC_1LE0LB_0RA0LE_0RB0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_13 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1LE0RG_0RE0LA_0LE1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LE_1RE0LG_0LE0RA_0RE1RF_0LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_14 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RC_0RE0RE_0LF0RD_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LC_0LE0LE_0RF0LD_1RG1RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_15 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0LA_1RE0LF_1LA0RB_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0RA_1LE0RF_1RA0LB_0RE0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_16 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE0RE_0LA1LA_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE0LE_0RA1RA_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_17 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE1RB_0LE1LF_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE1LB_0RE1RF_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD---_1LE0LD_1LA1LD_1RB0LD_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD---_1RE0RD_1RA1RD_1LB0RD_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD---_1LE0LD_1LA1LD_1RB1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD---_1RE0RD_1RA1RD_1LB1LE_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_20 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RF_1LE0LF_---0LA_1LA0RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LF_1RE0RF_---0RA_1RA0LD_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_21 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RE_1LB0LB_0LA0RA_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LE_1RB0RB_0RA0LA_1LG1RB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_22 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RG_1LB1RD_0RA0LA_1LB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LG_1RB1LD_0LA0RA_1RB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4830_23 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LD---_0RE1RD_1LF0RG_1LA0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1RD---_0LE1LD_1RF0LG_1RA0RB_1LB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4830_24 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RB_0LE0LG_---0LA_1LF0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0LB_0RE0RG_---0RA_1RF0RG_1RB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
