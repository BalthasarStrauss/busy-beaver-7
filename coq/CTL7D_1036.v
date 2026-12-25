(* CTL7D_1036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1036) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RB1LD_1LE0LB_1RF1LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LB1RD_1RE0RB_1LF1RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_---1LD_0LE1LF_1RA0LB_0LA0LG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_---1RD_0RE1RF_1LA0RB_0RA0RG_0RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA0LD_1RE0LF_0RB1LD_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA0RD_1LE0RF_0LB1RD_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RF_1LE0RG_1LF1LE_0RA0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD1LF_1RE0LG_1RF1RE_0LA0RG_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_04 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1LB1LD_1RF0RA_1RG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1RB1RD_1LF0LA_1LG---_0LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1036_05 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD1LF_1RE0LD_0RA1RG_0LB1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1RD1RF_1LE0RD_0LA1LG_0RB1RA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_06 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_1RA0LE_1LD0LD_1LG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_1LA0RE_1RD0RD_1RG0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_07 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_0RG1LB_1LF0LE_0LD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_0LG1RB_1RF0RE_0RD1RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1036_08 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_0LE0LD_1LF1LD_1RF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LF_0RE0RD_1RF1RD_1LF0LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_09 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD1RA_1LE1RA_0LF0LA_1LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD1LA_1RE1LA_0RF0RA_1RB0RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1036_10 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RA_0RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LA_0LD0LG_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1036_11 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RC_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_12 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE0RD_1LB---_1RA0LF_1RC1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1LE0LD_1RB---_1LA0RF_1LC1RG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1036_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RA1LD_1LC0LA_1LG1RA_1RE0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1LA1RD_1RC0RA_1RG1LA_1LE0LD_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1036_14 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LA1LD_0LE1LC_0LF1RB_1LA---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_1RA1RD_0RE1RC_0RF1LB_1RA---_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_15 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1RA_1LB1LD_---1RF_1RG1RE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1LA_1RB1RD_---1LF_1LG1LE_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_16 : ~halts (TM_from_str "1RB0RE_0RC0LC_0LD0LG_1LA1LD_---1RF_1LB1RF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_0RD0RG_1RA1RD_---1LF_1RB1LF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_17 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD0LF_1LA1LC_---0RF_1RG1RC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RD0RF_1RA1RC_---0LF_1LG1LC_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_18 : ~halts (TM_from_str "1RB0RE_0RC0LC_1RD0RF_1RE---_0LF1RA_0LG1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1LD0LF_1LE---_0RF1LA_0RG1RF_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_19 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RA_0LE0LF_1LF1LD_1RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0LA_0RE0RF_1RF1RD_1LA0RC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_20 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1RA_1LE1LF_1RA0LF_0LD0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1LA_1RE1RF_1LA0RF_0RD0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_21 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD1LF_1LA1RG_---0LF_1RG0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_1RD1RF_1RA1LG_---0RF_1LG0RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_22 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD---_1LE0LB_1RF1LA_0RA1RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD---_1RE0RB_1LF1RA_0LA1LG_1RG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_23 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0LA_0LA1LA_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0RA_0RA1RA_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1036_24 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RA_0LE0LG_0RG0RF_0LC---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LA_0RE0RG_0LG0LF_0RC---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
