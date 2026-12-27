(* CTL7D_5425.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5425) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RD0LD_1LB0LE_1RF0LF_0RG---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_0LD0RD_1RB0RE_1LF0RF_0LG---_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5425_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD1RA_1RE0LD_1LF---_1RG1LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD1LA_1LE0RD_1RF---_1LG1RF_0RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_02 : ~halts (TM_from_str "1RB0RD_0LC0LD_1RE1LD_1RC1LB_0RF1RD_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_1LE1RD_1LC1RB_0LF1LD_---1LG_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_03 : ~halts (TM_from_str "1RB0RD_0RC0LF_1RD1LA_0RE0LC_1LB1RG_---1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1LD1RA_0LE0RC_1RB1LG_---1RD_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_04 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RF_1LE1RG_1RB1LF_0LE0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LF_1RE1LG_1LB1RF_0RE0RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_05 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_1RA1RE_0RB0LB_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA1RB_1LA1LE_0LB0RB_1RG1LB_---1RD") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5425_06 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RD0LC_0LE1RF_1LC0RA_0LE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LD0RC_0RE1LF_1RC0LA_0RE0LG_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5425_07 : ~halts (TM_from_str "1RB0RD_1LC1LE_---1RD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_---1LD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_---1RA_0RE1RC_1LF1LE_1LF0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---1LA_0LE1LC_1RF1RE_1RF0RG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_09 : ~halts (TM_from_str "1RB0RD_1RC0LG_1RD---_1LD0LE_1RF1LE_0RA0LD_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1LD---_1RD0RE_1LF1RE_0LA0RD_1LE0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_10 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1LE_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1RE_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_11 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RD0LB_0RA1RD_1LB0LB_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LD0RB_0LA1LD_1RB0RB_1LG1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RF0LD_1LE---_1LB0LB_0RA1RF_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LF0RD_1RE---_1RB0RB_0LA1LF_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5425_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RD1LB_1RF0LG_---1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RB_1LD1RB_1LF0RG_---1RD_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5425_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RD1LB_1RF0LG_---1LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RB_1LD1RB_1LF0RG_---1RG_1RA1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_15 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RA0LD_0RB0LF_0LE1RC_0LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1LA0RD_0LB0RF_0RE1LC_0RG0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_16 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RA0LD_0RB0LF_0LE1RC_1LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1LA0RD_0LB0RF_0RE1LC_1RG0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5425_17 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LB_0LC1RA_1RA1RF_1LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LD0RB_0RC1LA_1LA1LF_1RA0LG_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5425_18 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RE1LD_1LB1RA_1RG1RB_0LB0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LE1RD_1RB1LA_1LG1LB_0RB0LD_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_19 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RF_0LG0LA_1LF1LB_1LB1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LF_0RG0RA_1RF1RB_1RB1LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_20 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD---_1RE1RA_1LF0RG_0LA0LE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_0LD---_1LE1LA_1RF0LG_0RA0RE_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5425_21 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LC_1RA1RG_1LD1RF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0RD1RC_1LE0RC_1LA1LG_1RD1LF_0LA0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5425_22 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LD_0LE1RF_1LA0LG_0RA1RA_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_---1RD_0RE1LF_1RA0RG_0LA1LA_1LE1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5425_23 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RE1LD_1LC0LC_0RG1RA_1RB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LE1RD_1RC0RC_0LG1LA_1LB1RF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5425_24 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LD1LC_0RE1LC_1RA---_0RB1LE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_0RD1RC_0LE1RC_1LA---_0LB1RE_1RF0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
