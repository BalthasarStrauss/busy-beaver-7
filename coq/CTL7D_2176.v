(* CTL7D_2176.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2176) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0LD_1LE0RB_1RB1LF_0RA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0RD_1RE0LB_1LB1RF_0LA0RA_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_01 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC0RD_1RG0LE_1LF---_1LD1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC0LD_1LG0RE_1RF---_1RD1RG_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_02 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0RE_1LE1LB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0LE_1RE1RB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_03 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD---_1LD1RE_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0RD---_1RD1LE_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LG_0LE0RG_0RF---_1LA1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1RG_0RE0LG_0LF---_1RA1LA_1RD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_05 : ~halts (TM_from_str "1RB0LG_1LC---_0LD0LC_1LE1RF_1RE0RD_1RA1RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RD0RC_1RE1LF_1LE0LD_1LA1LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_06 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LD_1RE1LD_0RF1LA_1LC1RE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD0RD_1LE1RD_0LF1RA_1RC1LE_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_07 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LA1LD_0LE0RF_1RF0LE_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RA1RD_0RE0LF_1LF0RE_1LA1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_08 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_0RB1LC_0LF0RF_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_0LB1RC_0RF0LF_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1LC_1RF0LE_0LC1LD_1LD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD1RC_1LF0RE_0RC1RD_1RD1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2176_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0RD_---1LA_1RF0LF_1LA1LF_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LE0LD_---1RA_1LF0RF_1RA1RF_0RF1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1RD_1LE1LD_0RB1LA_1RD---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1LD_1RE1RD_0LB1RA_1LD---_1RC0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_12 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LD1LA_1RE---_0RF1RE_0LB1RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RD1RA_1LE---_0LF1LE_0RB1LE_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_13 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0LB_1RE1RD_1LF0RC_---0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1LD0RB_1LE1LD_1RF0LC_---0RA_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2176_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0RE0LF_1LD1RE_1LA1RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_0LE0RF_1RD1LE_1RA1LD_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1LA0LC_0LA0RF_0RA---_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1RA0RC_0RA0LF_0LA---_1LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RC0LE_1RF0LA_0RB0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1LC0RE_1LF0RA_0LB0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_17 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LD_1LE0RF_0LA1LE_1LE1RA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RD_1RE0LF_0RA1RE_1RE1LA_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RE_1LB---_1LF1RF_1LG0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LE_1RB---_1RF1LF_1RG0LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_---0LE_1LF1LF_1LA1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_---0RE_1RF1RF_1RA1RA_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_20 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0LF_0LA0LE_0LA0LC_0RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0RF_0RA0RE_0RA0RC_0LA0LF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_21 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RA_1LA1LD_---1LF_1RA1LB_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LA_1RA1RD_---1RF_1LA1RB_0LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0RF1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0LF1RE_---1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_23 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_1LD0LE_0RF1RE_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD---_1RD0RE_0LF1LE_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2176_24 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RA_1LF0LE_---0LC_1RB1RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LA_1RF0RE_---0RC_1LB1LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
