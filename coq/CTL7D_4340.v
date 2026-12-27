(* CTL7D_4340.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4340) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_00 : ~halts (TM_from_str "1RB0LA_1RC1LE_0LD1RF_---1RE_1LB0LB_0RC0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0RD1LF_---1LE_1RB0RB_0LC0LG_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_01 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD0RG_1RE1LC_---0RF_1LG1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD0LG_1LE1RC_---0LF_1RG1LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_02 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD1RG_1LE0RE_0LA0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD1LG_1RE0LE_0RA0RF_1RA---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_03 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD0LD_1LE0RG_0RE0LF_1LA---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1LD0RD_1RE0LG_0LE0RF_1RA---_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_04 : ~halts (TM_from_str "1RB0LB_1LC0RA_1LF0LD_1LE---_0RA1LG_1RG0RE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1RF0RD_1RE---_0LA1RG_1LG0LE_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_05 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LE1RD_0RC0RE_1LF0LG_0LA1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RE1LD_0LC0LE_1RF0RG_0RA1RE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4340_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LG1LD_0RE0LA_0RB0LF_1LE1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RG1RD_0LE0RA_0LB0RF_1RE1LA_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_07 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RB_1LE1RF_0LB---_0RG1LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LB_1RE1LF_0RB---_0LG1RA_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_08 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RD_1LA1RC_1LF1LE_---0LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LD_1RA1LC_1RF1RE_---0RG_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_09 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0RB_1LE0LE_1RC1LF_1LD1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LG_1LD0LB_1RE0RE_1LC1RF_1RD1RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_10 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0RB_0RE0RG_0RF1RC_1LA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0LB_0LE0LG_0LF1LC_1RA1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0LD0RE_0LE1LD_1RF0LF_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_0RD0LE_0RE1RD_1LF0RF_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_12 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF1LA_0RE0RF_1RA1RG_0LE1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF1RA_0LE0LF_1LA1LG_0RE1RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_13 : ~halts (TM_from_str "1RB0LC_0LC0RG_---0RD_1RE0LF_1LD1RA_0RG0LD_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_---0LD_1LE0RF_1RD1LA_0LG0RD_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_14 : ~halts (TM_from_str "1RB0LC_0LC1LE_1RC0RD_1LA1RD_---1LF_1LG0LB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RE_1LC0LD_1RA1LD_---1RF_1RG0RB_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_15 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LF_1LA1RF_1LC1RE_1LG0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RF_1RA1LF_1RC1LE_1RG0LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4340_16 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1RE_1LE1LG_1RC0RA_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1LE_1RE1RG_1LC0LA_1LG---_0LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4340_17 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0RC_1LA0LE_0RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0LC_1RA0RE_0LG0RE_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_18 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LF_1RA1RE_1LF1LB_1LG1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB1RF_1LA1LE_1RF1RB_1RG1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_19 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE0RA_1RA0LA_0LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE0LA_1LA0RA_0RG0LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1RB0RF_1RD---_1RA0LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1LB0LF_1LD---_1LA0RF_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4340_21 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0RC_1LE0LB_1LA0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0LC_1RE0RB_1RA0RE_0LG---_1LD0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_22 : ~halts (TM_from_str "1RB0LC_1LB1RA_1RE1LD_1LA1LC_---0RF_1RG1RF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_1LE1RD_1RA1RC_---0LF_1LG1LF_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_23 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_1RG0RE_1LE0LF_1LG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RC_1LG0LE_1RE0RF_1RG---_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4340_24 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RF0LD_0LE1LA_0RC1RA_1LG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LF0RD_0RE1RA_0LC1LA_1RG---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
