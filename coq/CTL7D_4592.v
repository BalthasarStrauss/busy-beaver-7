(* CTL7D_4592.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4592) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RE_0RB0LD_1LA1LE_1RB0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LE_0LB0RD_1RA1RE_1LB0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_01 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LB1LD_1LE1RA_1RA---_1LG1RE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RB1RD_1RE1LA_1LA---_1RG1LE_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_02 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_1LE0LF_0RF---_1LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_1RE0RF_0LF---_1RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1LG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1RG0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_04 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LF_0RE0RD_1LF1RE_1RF0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0RF_0LE0LD_1RF1LE_1LF0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_05 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RF1RA_1LE1RA_0RD0LE_0LD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LF1LA_1RE1LA_0LD0RE_0RD1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_06 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LF_0RE1LD_1RA0LD_0LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_0RD1RF_0LE1RD_1LA0RD_0RG1RC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_07 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RC_1RG1RF_1LB1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LC_1LG1LF_1RB1LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_08 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0LF1RF_0RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0RF1LF_0LC1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4592_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA0LD_0LC1LD_0RF0RG_---1LB_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RA0RD_0RC1RD_0LF0LG_---1RB_1RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LB1RD_1RG1LA_1LB0RE_1LD1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RB1LD_1LG1RA_1RB0LE_1RD1LC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_11 : ~halts (TM_from_str "1RB1RE_1RC1RB_0LD0RG_0LF1LA_1LF0RE_1LD1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_0RD0LG_0RF1RA_1RF0LE_1RD1LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_12 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1LD_1LC0LC_0RA0LE_0RC1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE1RD_1RC0RC_0LA0RE_0LC1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_13 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LB1LD_1LE1LG_0RF1LE_1RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RB1RD_1RE1RG_0LF1RE_1LA0RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1RE1LB_0LG1RF_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---1RD_1LE1RB_0RG1LF_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LC_1RE1LE_0RF1LE_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD1RC_1LE1RE_0LF1RE_1LA0RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4592_16 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RG_0RD1LE_1RF0LD_1RD1RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LG_0LD1RE_1LF0RD_1LD1LC_1LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4592_17 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LA_1RE0RB_1LB1RC_1LB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RA_1LE0LB_1RB1LC_1RB0RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4592_18 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RF0LD_1LE0LC_1RF0RB_1RA1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LF0RD_1RE0RC_1LF0LB_1LA1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4592_19 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_0RE0LC_1RF0LE_1RA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_0LE0RC_1LF0RE_1LA0LF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
