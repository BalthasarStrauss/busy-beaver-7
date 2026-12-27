(* CTL7D_5370.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5370) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_00 : ~halts (TM_from_str "1RB0LB_0RC1RB_0RD1RG_1LE1LD_1LE0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_0LD1LG_1RE1RD_1RE0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5370_01 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA1LC_1RF0RG_---1LC_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD1LE_0RA1RC_1LF0LG_---1RC_1LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_02 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE0LA_1LF1LE_0RB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE0RA_1RF1RE_0LB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_03 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE1RE_1LF1LE_0RB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE1LE_1RF1RE_0LB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RF0RD_1RE1RG_1LB0RD_0LE---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0LF0LD_1LE1LG_1RB0LD_0RE---_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5370_05 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD1RF_0RE0LD_1RB1LC_0RG0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_1RD1LF_0LE0RD_1LB1RC_0LG0LB_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5370_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LC1LA_1RA1RE_1RF0RF_0LG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RC1RA_1LA1LE_1LF0LF_0RG1RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5370_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LC1LA_1RA1RE_1RF0RG_0LF1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RC1RA_1LA1LE_1LF0LG_0RF1RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF1RD_1RG1RE_1RC0LA_1LE0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF1LD_1LG1LE_1LC0RA_1RE0LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_09 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_0RF0RG_1LB0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_0LF0LG_1RB0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_10 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_0RF0RG_1LB1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_0LF0LG_1RB1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5370_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LA1LD_1RE1LG_---0LF_0RA1RC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1RA1RD_1LE1RG_---0RF_0LA1LC_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_12 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LF_1RE1RB_1LE1LA_1RG1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RF_1LE1LB_1RE1RA_1LG1LF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE0RE_1LF1LA_0RB1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE0LE_1RF1RA_0LB1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_14 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_1LE1LA_1LF1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE1LB_1RE1RA_1RF1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_15 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_1LF1LA_0RB1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE1LB_1RF1RA_0LB1RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_16 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_1LF1LA_0RB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE1LB_1RF1RA_0LB1LG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_17 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD1RG_1RE1RB_1LE1LA_1RB0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD1LG_1LE1LB_1RE1RA_1LB0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_18 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LB_1RC0RE_1RD1RF_1LD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA1RB_1LC0LE_1LD1LF_1RD0LG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_19 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LB_1RC0RE_1RD1RF_1LD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA1RB_1LC0LE_1LD1LF_1RD1LG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_20 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_1RE1LA_1RA1LC_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_1LE1RA_1LA1RC_---0LG_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_21 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_1RE1LA_1RA1LC_---1RG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_1LE1RA_1LA1RC_---1LG_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_22 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LD1LA_---1RF_1LA0LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RD1RA_---1LF_1RA0RA_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_23 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RE_0RE1LA_1RA1LC_---1RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD0LE_0LE1RA_1LA1RC_---1LG_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5370_24 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RF1RE_1RB---_1RG0RA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LF1LE_1LB---_1LG0LA_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
