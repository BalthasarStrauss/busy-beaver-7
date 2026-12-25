(* CTL7D_332.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 332) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RA_0LA0LF_1RF0LA_1LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LA_0RA0RF_1LF0RA_1RE1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RA_0LA1RE_1RF0LA_1LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LA_0RA1LE_1LF0RA_1RE0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RA_0LA1RE_1RF0LA_1LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LA_0RA1LE_1LF0RA_1RE1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_03 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RA_1LD1RE_1RF0LA_1LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LA_1RD1LE_1LF0RA_1RE0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RA_1LD1RE_1RF0LA_1LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LA_1RD1LE_1LF0RA_1RE1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1LE1LA_1LF0LC_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD1RA_1RE1RA_1RF0RC_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RC_0LE0RF_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LC_0RE0LF_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RC_0LE1RB_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LC_0RE1LB_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_0LD---_1LA1LE_1RF0LA_0RG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_0RD---_1RA1RE_1LF0RA_0LG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_0RD0RD_1LE1RB_1LF1LD_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_0LD0LD_1RE1LB_1RF1RD_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_332_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_0LE1RG_0LC1LA_0RG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_0RE1LG_0RC1RA_0LG1RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_1LC0RA_1LC1LF_1LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_1RC0LA_1RC1RF_1RD0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_1LC0RA_1LC1LF_1LD1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_1RC0LA_1RC1RF_1RD1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_1LC0RA_1LC1LF_1LD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_1RC0LA_1RC1RF_1RD1LG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_332_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_1LC0RC_---0LF_1RG0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_1RC0LC_---0RF_1LG0RG_1LD1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_15 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1LC1RC_1LG1LF_1LA---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1RC1LC_1RG1RF_1RA---_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_16 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1RC0LG_1LF---_1LC1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1LC0RG_1RF---_1RC1RB_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_17 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1RE0LB_1LF0RA_1LC1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1LE0RB_1RF0LA_1RC1RE_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_18 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RB_1RE0LF_1LD0RG_1LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LB_1LE0RF_1RD0LG_1RD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_19 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RF_1LC1RC_1RA1LA_1RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LF_1RC1LC_1LA1RA_1LG1RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_20 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC0LD_1RA1LA_0LG1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC0RD_1LA1RA_0RG1RF_0RA0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_21 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0LE_1LC0RA_1LF1LG_0LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD0RE_1RC0LA_1RF1RG_0RA0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_22 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RF_1LA1RC_0LD0LE_1LG---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD1LF_1RA1LC_0RD0RE_1RG---_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_23 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_1RA0RG_1LA1LF_1RD1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_1LA0LG_1RA1RF_1LD1RE_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_332_24 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0LC_0LE0LG_1RA0LF_1RE0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0RC_0RE0RG_1LA0RF_1LE0RB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
