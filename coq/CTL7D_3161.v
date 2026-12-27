(* CTL7D_3161.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3161) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_00 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LE_1RE1RF_0LD0RD_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD1RE_1LE1LF_0RD0LD_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RG_1LE0RB_1LF0LB_1RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LG_1RE0LB_1RF0RB_1LA0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RG_0LA0RE_0LC1LF_0LD1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LG_0RA0LE_0RC1RF_0RD1RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_03 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD0RG_1LC0LE_1RA0LB_0LE0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD0LG_1RC0RE_1LA0RB_0RE0LD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_04 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LC_1LE1LD_1LA1LG_0RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RC_1RE1RD_1RA1RG_0LA1LB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_05 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LD_1LE1LD_1LA0LG_1RF0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RD_1RE1RD_1RA0RG_1LF0LC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_06 : ~halts (TM_from_str "1RB0RF_1RC1RC_1LD0LG_1LE1LD_1RA0LC_1LB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LC_1RD0RG_1RE1RD_1LA0RC_1RB1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_07 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB1LF_---0LE_1LC1LE_1RE0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RB1RF_---0RE_1RC1RE_1LE0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3161_08 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB1RA_0RF0LE_0LC1LD_1RB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RB1LA_0LF0RE_0RC1RD_1LB0LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_09 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD0RG_1LE1LD_0LF0LE_1LG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD0LG_1RE1RD_0RF0RE_1RG1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_10 : ~halts (TM_from_str "1RB0RG_0LC1LB_---0RD_1LE0LC_0LF1LF_1LG0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_---0LD_1RE0RC_0RF1RF_1RG0RD_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD---_1LE1RD_1RA0LF_1LD1LF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD---_1RE1LD_1LA0RF_1RD1RF_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3161_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RE_0LE1LC_1RB1LF_0LA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LE_0RE1RC_1LB1RF_0RA0RD_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_1LE1LA_1RF0LD_---0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD1LA_1RE1RA_1LF0RD_---0LG_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_14 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD1LE_1RE1RF_1LF0RD_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD1RE_1LE1LF_1RF0LD_1LA0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_15 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LF_1RE1LC_0LB1LF_1LE0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RF_1LE1RC_0RB1RF_1RE0RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_16 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0RF_1LE1RD_1RA0LE_1LA1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0LF_1RE1LD_1LA0RE_1RA1LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_17 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LG1RD_1LE1LF_1RD1LD_---0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_1RG1LD_1RE1RF_1LD1RD_---0RG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_18 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_1RE0RF_1RC1LA_1RE0LE_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_1LE0LF_1LC1RA_1LE0RE_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_19 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_20 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB1LD_1LC0LC_---1RF_1RA0LB_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB1RD_1RC0RC_---1LF_1LA0RB_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_21 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_1LE0RC_1LB0RF_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RB_1RE0LC_1RB0LF_0LB1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3161_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_1LE0LC_0RF0LB_0RD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_1RE0RC_0LF0RB_0LD1RA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3161_23 : ~halts (TM_from_str "1RB0RG_1LC0RB_0RE0LD_0LC0LA_0RF1RC_1RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0LE0RD_0RC0RA_0LF1LC_1LA0RF_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3161_24 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LE0LD_0RC1LB_1LF---_1RA0LF_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RE0RD_0LC1RB_1RF---_1LA0RF_1LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
