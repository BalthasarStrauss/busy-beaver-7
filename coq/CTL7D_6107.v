(* CTL7D_6107.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6107) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RD_0LA1RA_1LF1LD_1LG0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LD_0RA1LA_1RF1RD_1RG0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA1RF_0LD0RA_0LA0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA1LF_0RD0LA_0RA0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA1RF_0LD0RA_0LA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA1LF_0RD0LA_0RA1RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RD_0LA1RA_1LF0LB_0RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LD_0RA1LA_1RF0RB_0LB0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_1LE0LF_0RG1LC_0LA1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_1RE0RF_0LG1RC_0RA1RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA1RA_1LA0LG_---0RG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA1LA_1RA0RG_---0LG_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RA0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD---_1LE0RD_1RF0LB_0LF1RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0LD---_1RE0LD_1LF0RB_0RF1LD_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_08 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RG_1LE0LG_---0LF_1LA1LD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LG_1RE0RG_---0RF_1RA1RD_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6107_09 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1RD_1RC1RA_---1LF_1RF0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC1LD_1LC1LA_---1RF_1LF0RG_0LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RE_1RD1LA_0RA1LF_1LG1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LE_1LD1RA_0LA1RF_1RG1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_11 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RD1LB_0RA1RD_1LF0LC_0LA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_0LD1RB_0LA1LD_1RF0RC_0RA1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD0LB_---1LE_1LF1RA_1RG1LG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD0RB_---1RE_1RF1LA_1LG1RG_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_13 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1RC_0LC1LA_1RE0RF_1RG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1RD1LC_0RC1RA_1LE0LF_1LG1RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0RE1LG_1RF1RF_0RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0LE1RG_1LF1LF_0LA0RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_15 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE1RD_---1RC_0RF0LA_0RB1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE1LD_---1LC_0LF0RA_0LB1LF_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_16 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RE0LD_0RE1LG_0RF---_1RB1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1LE0RD_0LE1RG_0LF---_1LB1LF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_17 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA0LD_1RA1LC_0RA1LF_---1LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LA0RD_1LA1RC_0LA1RF_---1RG_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_18 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RB1LD_0RE1LF_0RA1LE_0LG1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LB1RD_0LE1RF_0LA1RE_0RG1RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_19 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RC1LD_1LA0RD_0RC1LF_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LC1RD_1RA0LD_0LC1RF_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6107_20 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RB_0LE---_0LA1LF_0RG1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LB_0RE---_0RA1RF_0LG1RG_0RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_21 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RE_1LE1RA_0RG1LF_1LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LE_1RE1LA_0LG1RF_1RC0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_22 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1LC_1LD1LA_0RC0LF_0RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD1RC_1RD1RA_0LC0RF_0LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_23 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LG_0RA0LE_1RF0LC_0RA---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RG_0LA0RE_1LF0RC_0LA---_0LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6107_24 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LC_0LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RC_0RD0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
