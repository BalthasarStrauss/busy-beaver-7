(* CTL7D_2050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2050) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2050_00 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_1RB1RE_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_1LB1LE_0LA0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RA_1LE1LD_0LA1LC_1RG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LA_1RE1RD_0RA1RC_1LG1LA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2050_02 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RF_0LE1LE_1LA0LB_0LF0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LF_0RE1RE_1RA0RB_0RF0LG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_03 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD1RD_1LG0LE_---0RF_1RC1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD1LD_1RG0RE_---0LF_1LC1LA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD1LC_1LA1RE_0LC1RF_0RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD1RC_1RA1LE_0RC1LF_0LG1LD_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2050_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA1LD_1RB1LG_---1RF_0RC0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RA1RD_1LB1RG_---1LF_0LC0LD_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LF1LE_1RC1LA_1RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RF1RE_1LC1RA_1LD0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LB_0LE1LG_1LA1LC_0RA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD0RB_0RE1RG_1RA1RC_0LA0LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LB_1RF1LE_0LF0LG_0RA1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RB_1LF1RE_0RF0RG_0LA1RE_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF1LD_0LE0LA_1RC1LB_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF1RD_0RE0RA_1LC1RB_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_10 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RD_1LB1LA_---1RF_1RD0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1LD_1RB1RA_---1LF_1LD0LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2050_11 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LE0LD_1RA1LB_0RF1RF_0LG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1RE0RD_1LA1RB_0LF1LF_0RG1LE_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2050_12 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE0LD_1RA1LB_0RF1RF_1LG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE0RD_1LA1RB_0LF1LF_1RG1LE_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_13 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LD1LC_0LE0LA_1RE0RF_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_1RD1RC_0RE0RA_1LE0LF_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_14 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RF0LD_0RE0LA_1LB---_0RB0RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_1LF0RD_0LE0RA_1RB---_0LB0LG_1LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_15 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LF1RD_0RB0LE_---0RC_0LG0RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RF1LD_0LB0RE_---0LC_0RG0LA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_16 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_0LE0LA_1RE0RF_1RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_0RE0RA_1LE0LF_1LA1LG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_17 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_0RF1LE_0LF0LG_0RB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_0LF1RE_0RF0RG_0LB0RE_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_18 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_0RF1RG_1LG0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_0LF1LG_1RG0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_19 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RG_1RA1LA_---1LF_0LG0LB_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LG_1LA1RA_---1RF_0RG0RB_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RA_0LA1LE_---1LA_1LA0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0RD0LA_0RA1RE_---1RA_1RA0RG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RG_1RF1LE_1LD1LA_1RA0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LG_1LF1RE_1RD1RA_1LA0RA_---0RA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RF_1LA0RE_1LC---_0RG1RA_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LF_1RA0LE_1RC---_0LG1LA_0RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA---_1RF1LE_1LD1LG_1RA0LE_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA---_1LF1RE_1RD1RG_1LA0RE_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2050_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_0LD0LF_1LG---_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_0RD0RF_1RG---_1LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
