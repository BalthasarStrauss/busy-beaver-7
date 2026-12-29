(* CTL7D_6147.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6147) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_00 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RG_1LA1RD_1LB1LF_1RC---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_0RD0LG_1RA1LD_1RB1RF_1LC---_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LD1LE_1RE1LA_0RB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1LG_1RD1RE_1LE1RA_0LB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LC_0RE0LD_1RA0RF_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RC_0LE0RD_1LA0LF_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6147_03 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1LA_0RE0LF_1RC1RE_0LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1RA_0LE0RF_1LC1LE_0RA0RD_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RB_0LE1RA_0LD1LA_0RD---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LB_0RE1LA_0RD1RA_0LD---_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_0LC0LF_1RB0RD_0RA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_0RC0RF_1LB0LD_0LA0RA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_0LE0LD_0RA1LB_0RD1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RA1RD_0RE0RD_0LA1RB_0LD1LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6147_07 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RB_1RE1LC_0LB1LF_---1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD0LB_1LE1RC_0RB1RF_---1LG_1LA0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_08 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE0LG_1LA1LF_0LC0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE0RG_1RA1RF_0RC0LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE1LE_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE1RE_1LB0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RF0LD_0RE0LA_1LC1LG_1LD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0LF0RD_0LE0RA_1RC1RG_1RD1LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_11 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_12 : ~halts (TM_from_str "1RB0RC_0LA1RC_1LD1RA_1LE0RC_0RB1LF_0LG1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LC_1RD1LA_1RE0LC_0LB1RF_0RG1RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_13 : ~halts (TM_from_str "1RB0RC_0RC0RB_0RD0LG_0RE0RB_1LF---_0LF1RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_0LD0RG_0LE0LB_1RF---_0RF1LA_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6147_14 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0RC_0RE1LA_1LF1RG_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_0LD0LC_0LE1RA_1RF1LG_0RF1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_15 : ~halts (TM_from_str "1RB0RD_0RC1LC_0RD1LA_1LE0RF_0LE1RA_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RC_0LD1RA_1RE0LF_0RE1LA_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_16 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0RE_1LE1RA_1LB1LF_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0LE_1RE1LA_1RB1RF_1LG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_17 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1LE_1LD0LE_0LE1RA_0RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1RE_1RD0RE_0RE1LA_0LG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6147_18 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD1RA_0RC1LE_1LB1LE_0RG1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD1LA_0LC1RE_1RB1RE_0LG1LC_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_19 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_0LE0LD_1LA0RF_1RG---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LA_0RE0RD_1RA0LF_1LG---_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6147_20 : ~halts (TM_from_str "1RB1LB_0LC0RF_---0RD_1LE1LA_0RF0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_---0LD_1RE1RA_0LF0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_21 : ~halts (TM_from_str "1RB1LB_0LC1RA_0LB1RD_0RE0RE_1RF0RG_1LA---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LA_0RB1LD_0LE0LE_1LF0LG_1RA---_1RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_22 : ~halts (TM_from_str "1RB1LB_0RC1LA_0RD0LG_1RE---_1RF0LA_1RG1RE_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_0LD0RG_1LE---_1LF0RA_1LG1LE_0RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_23 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LE0RD_1LG0RC_1LF1RA_1LD---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_1RE0LD_1RG0LC_1RF1LA_1RD---_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6147_24 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LE1LD_1RA0RE_0RF0LB_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RE1RD_1LA0LE_0LF0RB_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
