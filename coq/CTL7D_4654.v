(* CTL7D_4654.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4654) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RA1LD_1RE1LA_1LG0RB_1LA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LA1RD_1LE1RA_1RG0LB_1RA0RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_01 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_1LE1LG_0RB1LF_0RG1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_1RE1RG_0LB1RF_0LG1RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4654_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1LA1LE_0RB0LC_0RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LF1RD_1RA1RE_0LB0RC_0LE1RG_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1LE---_0LF1LE_1RA1LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1RE---_0RF1RE_1LA1RG_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1LE_0RC1RD_1RA1LC_0LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB1RE_0LC1LD_1LA1RC_0RG1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD---_1RF0LE_1LA0LC_1LG0RD_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD---_1LF0RE_1RA0RC_1RG0LD_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1LC_1RF0LE_---0LD_0RG1LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1RC_1LF0RE_---0RD_0LG1RF_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_07 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0RB0LD_1RF0RD_1RA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LE1RD_0LB0RD_1LF0LD_1LA1LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_08 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RC_1LE0RF_1LA0LD_0RB1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LC_1RE0LF_1RA0RD_0LB1LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0RA_1RE0RB_1RF---_1LA1LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0LA_1LE0LB_1LF---_1RA1RG_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_10 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_0LF0LC_1RA---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_0RF0RC_1LA---_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LC1LA_1RB0LE_0LA1LF_0RB1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RC1RA_1LB0RE_0RA1RF_0LB1RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4654_12 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_1LE0RG_1RF0LF_1RE1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0RC_1RE0LG_1LF0RF_1LE1RA_1RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_13 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RE0LD_0LC---_0RE1RF_1LA0RE_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_1LE0RD_0RC---_0LE1LF_1RA0LE_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RF_0RE1LB_0RF---_1LG1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1LD0LF_0LE1RB_0LF---_1RG1LF_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE0LD_0LE0LC_1RA1LF_1RC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE0RD_0RE0RC_1LA1RF_1LC1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_16 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF1LG_1RF0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF1RG_1LF0LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_17 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF1LG_1RF1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF1RG_1LF1RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_18 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LD1RC_1LF1LE_0LA0LD_1RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_1RD1LC_1RF1RE_0RA0RD_1LG1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_19 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LD_1RA1LC_1RG1LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RD_1LA1RC_1LG1RF_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_20 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE1RA_1LE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LE1LA_1RE---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_21 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0LD_1RG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0RD_1LG0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RE_1LE1RD_0RD1LF_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LE_1RE1LD_0LD1RF_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4654_23 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD1RF_0LE1LD_0RB1LE_---0RC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD1LF_0RE1RD_0LB1RE_---0LC_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4654_24 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LC_1RE1RA_1LF1RD_1LE1LG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RC_1LE1LA_1RF1LD_1RE1RG_1RC1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
