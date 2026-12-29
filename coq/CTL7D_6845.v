(* CTL7D_6845.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6845) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6845_00 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA0RC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA0LC_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6845_01 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_02 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LC0LE_0LG1RC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RC0RE_0RG1LC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_03 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LC0RE_0LC1LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RC0LE_0RC1RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_04 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LC1LE_1RE0RD_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RC1RE_1LE0LD_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_05 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RA1LD_0LC0LE_1LC1RD_0RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LA1RD_0RC0RE_1RC1LD_0LD0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LF0RE_0LD0RC_1RG0LE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RF0LE_0RD0LC_1LG0RE_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LA_0LE---_1RE1LC_0RG0RF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RA_0RE---_1LE1RC_0LG0LF_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_08 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD1LC_1RE1LB_0RA---_1RG1RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD1RC_1LE1RB_0LA---_1LG1LA_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RC_0LB1RG_1RD1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LC_0RB1LG_1LD1LE_---1RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RB0RD_1RG1LC_1LF0LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LB0LD_1LG1RC_1RF0RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0RD_1LA1LE_1LC---_1RC0RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0LD_1RA1RE_1RC---_1LC0LG_1LB0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF0RD_0RA0RE_1LB1RC_0LD0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RF0LD_0LA0LE_1RB1LC_0RD0RE_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LE1RD_0RG1RC_1RF0LB_---1RA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1RE1LD_0LG1LC_1LF0RB_---1LA_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6845_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LA1LG_---0RF_0RC1RC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RA1RG_---0LF_0LC1LC_1RF1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG1LD_1LE0LC_1LF0LD_1RA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG1RD_1RE0RC_1RF0RD_1LA0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_16 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA1LB_0RG1RE_---0RA_0RG1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA1RB_0LG1LE_---0LA_0LG1LG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6845_17 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD1LB_0LE0RE_1RE1LC_1LG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD1RB_0RE0LE_1LE1RC_1RG0LA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_18 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD1RG_1LE---_0LA0LE_0LF1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD1LG_1RE---_0RA0RE_0RF1RE_0LG0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6845_19 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD1RB_0RE1LC_1RA0LD_1RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD1LB_0LE1RC_1LA0RD_1LD0LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6845_20 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RB_1LE0LC_0LA1RF_0RD0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LB_1RE0RC_0RA1LF_0LD0RG_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6845_21 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RD_1RE0LD_0LA0RA_0LC---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LD_1LE0RD_0RA0LA_0RC---_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_22 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD0LC_1RE0LC_1RG0RA_1RA1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD0RC_1LE0RC_1LG0LA_1LA1LD_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_23 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RA_0RA0LE_1LF0LD_0LD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LA_0LA0RE_1RF0RD_0RD0RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6845_24 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_0LE0LF_0LF---_1LB0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LG1RD_0RE0RF_0RF---_1RB0RF_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
