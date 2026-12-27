(* CTL7D_5336.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5336) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5336_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1RE0RA_0RF0RE_1LF1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_1LE0LA_0LF0LE_1RF1LG_1RC0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_01 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1RE_1LC0RB_0RA0LF_1LG1LF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1LE_1RC0LB_0LA0RF_1RG1RF_0LD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_02 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1RF_1LG1LE_0LD0RC_1LD0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD1LF_1RG1RE_0RD0LC_1RD0LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_03 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RG_1LE1RA_1LF1RE_0LG0LE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LG_1RE1LA_1RF1LE_0RG0RE_0LB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_04 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_0LF0LC_0RB0LF_1RA1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LE_0RF0RC_0LB0RF_1LA1RG_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_05 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA1RF_1LE1RB_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LE_0RA1LF_1RE1LB_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_06 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1LA_1LD1LA_1RA1RF_1RC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD1RA_1RD1RA_1LA1LF_1LC0LG_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_07 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1LA_1LD1LA_1RA1RF_1RC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD1RA_1RD1RA_1LA1LF_1LC1LG_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_08 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD1RA_1LE1RF_0LD0LA_1RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0LD1LA_1RE1LF_0RD0RA_1LG0RA_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_09 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE0LA_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE0RA_1RF1RE_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_10 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE1LE_1LF1LE_0RC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE1RE_1RF1RE_0LC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_11 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1LE1RF_0RE1RC_0RC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1RE1LF_0LE1LC_0LC1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_12 : ~halts (TM_from_str "1RB0LB_1LC0LC_1RE1RD_1RG1RC_1LF1RA_0RC0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RC_1LE1LD_1LG1LC_1RF1LA_0LC0RA_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RG1LA_1RA1RE_1RF0RF_0LC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0LG1RA_1LA1LE_1LF0LF_0RC1RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LC1LA_1RA1RE_1RF1RG_0LC1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RC1RA_1LA1LE_1LF1LG_0RC1RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_15 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE0LD_0LB0RE_1RG1RF_1RB---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_1LE0RD_0RB0LE_1LG1LF_1LB---_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_16 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RF_1RE1RB_1LE1LA_1LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LF_1LE1LB_1RE1RA_1RG---_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1LE1RB_1RE0RF_1LF1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1RE1LB_1LE0LF_1RF1LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_18 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE0RE_1LF1LA_0RB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE0LE_1RF1RA_0LB1RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1RB_1LF1LA_---1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1LB_1RF1RA_---1RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_20 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1RB_1LF1LA_0RE0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1LB_1RF1RA_0LE0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_21 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1RB_1LF1LA_0RE1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1LB_1RF1RA_0LE1RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5336_22 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD1RF_1LE1RA_0RC0LA_1RG1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1LD1LF_1RE1LA_0LC0RA_1LG1LC_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_23 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD1RF_1LB0LD_0RF1LD_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD1LF_1RB0RD_0LF1RD_0LA0LG_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5336_24 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0RE_0LF0LE_1RA0LF_1LB1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0RD0LE_0RF0RE_1LA0RF_1RB1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
