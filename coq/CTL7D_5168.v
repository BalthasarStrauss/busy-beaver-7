(* CTL7D_5168.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5168) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB0LA_1RF0RG_0LF0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB0RA_1LF0LG_0RF0LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_1RF1RA_1LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_1LF1LA_1RA1LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1RD_1LG0LE_1RG1LF_0LD1LA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1LD_1RG0RE_1LG1RF_0RD1RA_1LA1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LD_1LA0LE_0LD1LF_0RA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RD_1RA0RE_0RD1RF_0LA0RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1LD_1RA0LG_1RA0LF_0LA---_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RF1RD_1LA0RG_1LA0RF_0RA---_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LE0LE_1RF0LB_0LC0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RE0RE_1LF0RB_0RC0LG_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5168_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LC1LB_---0RF_1RF0RB_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RC1RB_---0LF_1LF0LB_0LD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5168_07 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RA_0RF0LE_1RB0LF_1LG0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LA_0LF0RE_1LB0RF_1RG0RG_1LC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_08 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD0RB_0LA1RA_1LF---_0LA1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD0LB_0RA1LA_1RF---_0RA1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_09 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LB_1RF1LE_0RC0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1RB_1LF1RE_0LC0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_10 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LB_0RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5168_11 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RF1RD_1LE1LF_---0LB_1RA0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1LF1LD_1RE1RF_---0RB_1LA0RG_1LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5168_12 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE1LE_0LF1LE_0RG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE1RE_0RF1RE_0LG0RE_1LC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_13 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LF_0LE0LB_1RF0LD_1RA---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RF_0RE0RB_1LF0RD_1LA---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_14 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RA_1RE1RB_1LA0LG_---1LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LA_1LE1LB_1RA0RG_---1RG_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_15 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0LA_1LC1LE_1RG0LG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0RA_1RC1RE_1LG0RG_0RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_16 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LA_1RF1LE_1LD---_1LB0RG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RA_1LF1RE_1RD---_1RB0LG_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LA_1RF1LE_1LD---_1LB0RG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RA_1LF1RE_1RD---_1RB0LG_1LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_18 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RA0LD_1LE0LB_1RC0RC_1RG---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LA0RD_1RE0RB_1LC0LC_1LG---_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_19 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RA0LD_1LE0LB_1RC0RC_1RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LA0RD_1RE0RB_1LC0LC_1LG---_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_0LE0LB_1RE1RA_1LD0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_0RE0RB_1LE1LA_1RD0RG_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_21 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LB_1RE1LC_0RA0RD_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RB_1LE1RC_0LA0LD_1LG0RB_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_22 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RD1LB_1LB0RE_---0RC_1LB0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LD1RB_1RB0LE_---0LC_1RB0RG_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5168_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA1LD_1LE0LE_0LF1LD_1RG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LA1RD_1RE0RE_0RF1RD_1LG0RC_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5168_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD1LB_0RE0LC_0RA1RE_0RG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD1RB_0LE0RC_0LA1LE_0LG1RC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
