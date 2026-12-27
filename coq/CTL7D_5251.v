(* CTL7D_5251.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_00 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC0RD_0LF1LE_0LD1LG_1RA1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC0LD_0RF1RE_0RD1RG_1LA1RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_01 : ~halts (TM_from_str "1RB0RB_1LC0RF_0RG0LD_0RE1LE_0LF0RC_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0LG0RD_0LE1RE_0RF0LC_1LA0RF_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_02 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF1RD_---0LE_1RA0LB_0LE1LC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF1LD_---0RE_1LA0RB_0RE1RC_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_03 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RD1RB_1LE0RA_1LF0LE_0LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1LD1LB_1RE0LA_1RF0RE_0RG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1LE0RF_0RB0LG_1LB0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1RE0LF_0LB0RG_1RB0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_05 : ~halts (TM_from_str "1RB0RB_1RC0RD_0RD---_1RE0RA_1LF0RG_0LG0LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_0LD---_1LE0LA_1RF0LG_0RG0RE_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5251_06 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1RE_1LF1LE_1LA0LD_0RG0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1LE_1RF1RE_1RA0RD_0LG0RG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_07 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RE0LD_0RE1LB_1RF0LF_1RB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LE0RD_0LE1RB_1LF0RF_1LB1LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5251_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LA1LD_0LE1LC_1RA0LE_---1RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RA1RD_0RE1RC_1LA0RE_---1LG_0LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LC_1LE1RF_0RF0LE_1RA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RC_1RE1LF_0LF0RE_1LA1LF_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_10 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0RA0LE_0LC1LF_0LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LA_0LA0RE_0RC1RF_0RG0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_11 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0RA1RE_0LC1LF_1LG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LA_0LA1LE_0RC1RF_1RG0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5251_12 : ~halts (TM_from_str "1RB0RD_1LC0LC_0RA1LB_0RG0LE_1LF0RC_1RE---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_0LA1RB_0LG0RE_1RF0LC_1LE---_0RG1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_13 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA1LB_0LF0RE_1RB0RC_0LG---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LA1RB_0RF0LE_1LB0LC_0RG---_1RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_14 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_1LC0LB_---1RF_0RA1RE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1RD_1RC0RB_---1LF_0LA1LE_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_15 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LC0LB_---1RF_0RA1RE_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_1RC0RB_---1LF_0LA1LE_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_16 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_1RE0RC_1RF0LE_0RG1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA0RB_1LE0LC_1LF0RE_0LG1RC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_17 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LE1LD_1LC0LB_0RF0LG_0RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RE1RD_1RC0RB_0LF0RG_0LA1LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_18 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE1LD_1LC0LB_---1RF_0LG1RE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LE1RD_1RC0RB_---1LF_0RG1LE_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_19 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1RE0LB_1LG1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1LE0RB_1RG1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_20 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA1LB_---0RE_1RF0LE_1RA0LC_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA1RB_---0LE_1LF0RE_1LA0RC_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5251_21 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RA0LD_1RA1LE_0LF0LC_1LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LA0RD_1LA1RE_0RF0RC_1RG1RA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LD1RC_0RB0LE_1LD1LF_0LG1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RD1LC_0LB0RE_1RD1RF_0RG1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_23 : ~halts (TM_from_str "1RB0RD_1LC1RF_---1LD_1RA0LE_0LC0LF_0RG0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_---1RD_1LA0RE_0RC0RF_0LG0RG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5251_24 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RG1LD_1RA0LE_0LC1LA_0RC0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LG1RD_1LA0RE_0RC1RA_0LC0RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
