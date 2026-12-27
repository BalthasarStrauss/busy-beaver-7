(* CTL7D_3027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3027) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RE0LD_0RA1RA_1RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LE0RD_0LA1LA_1LG0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LC_1LE1LE_1RA1LD_---0RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LD0RC_1RE1RE_1LA1RD_---0LG_0RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3027_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_0LE0LF_1LF0LB_1RB0RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---1RD_0RE0RF_1RF0RB_1LB0LA_1LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_03 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RD_1LE1LB_0RA1RG_0RE1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LD_1RE1RB_0LA1LG_0LE1LC_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD---_0LE1LD_1LF1LD_1LG0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD---_0RE1RD_1RF1RD_1RG0RB_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_05 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RC_1RE0RA_1LF0LE_1RD1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0LC_1LE0LA_1RF0RE_1LD1LG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3027_06 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RG_1RE0RA_1LA0LE_---1LE_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0LG_1LE0LA_1RA0RE_---1RE_1LD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3027_07 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD1LC_1RE0LC_1RB0RA_0LE1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD1RC_1LE0RC_1LB0LA_0RE1LG_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_08 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD---_1RE0LE_0RF1LG_1LD0LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0LD---_1LE0RE_0LF1RG_1RD0RF_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1LF_1LA1RE_1LC1RF_0LC0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1RF_1RA1LE_1RC1LF_0RC0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD---_1RE1RG_1LA1LE_0RD0LB_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD---_1LE1LG_1RA1RE_0LD0RB_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_11 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF1LD_0RE1LC_1RC1LB_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF1RD_0LE1RC_1LC1RB_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_12 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RA0RD_1LE0RE_0LF---_0LG1LG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_0LA0LD_1RE0LE_0RF---_0RG1RG_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_13 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LD0RD_0RE0LF_1RC1RA_1LC1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_1RD0LD_0LE0RF_1LC1LA_1RC1RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_14 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RA0LD_1LE1LD_1LB0RF_0RC1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_0LA0RD_1RE1RD_1RB0LF_0LC1LE_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_15 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD0RB_1LE0LC_1RF0LD_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD0LB_1RE0RC_1LF0RD_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_16 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RB1LD_1LE0LC_1RF0LD_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LB1RD_1RE0RC_1LF0RD_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_17 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RF_1LE1RB_0LB0LD_1RA---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0LF_1RE1LB_0RB0RD_1LA---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3027_18 : ~halts (TM_from_str "1RB1RG_0RC1LB_0RD1RE_1LE---_1LF0RG_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0LD1LE_1RE---_1RF0LG_0RG0RF_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_19 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_20 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD0LE_1LD0LA_1RF---_1RA0LG_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD0RE_1RD0RA_1LF---_1LA0RG_0RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_21 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_0LC1LG_0RC1LF_1LG0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_0RC1RG_0LC1RF_1RG0LA_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_22 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RE1LD_1LB1LF_1RB1RE_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LE1RD_1RB1RF_1LB1LE_1RB0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_23 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RE0LD_1RC0LC_1RA0RC_0LD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LE0RD_1LC0RC_1LA0LC_0RD1RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3027_24 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_0LC0LF_1RA1RB_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE0RD_0RC0RF_1LA1LB_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
