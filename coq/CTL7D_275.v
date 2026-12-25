(* CTL7D_275.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 275) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_1RE0LC_1RF1LG_1RB1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RA1LC_1LE0RC_1LF1RG_1LB1LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_275_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1LC_---1RE_1LF0RG_0LG0LC_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LA1RC_---1LE_1RF0LG_0RG0RC_1LD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_275_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LC_---1RE_1LF0RC_1LC0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RC_---1LE_1RF0LC_1RC0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_275_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LC_---1RE_1LF0RC_1RC0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RC_---1LE_1RF0LC_1LC0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_04 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RA1LC_1RA0LE_1RD1LG_---1RD_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1LA1RC_1LA0RE_1LD1RG_---1LD_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_275_05 : ~halts (TM_from_str "1RB0LD_0LC1LC_1LE0RD_1LB1RF_1LA1RC_---0RG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RC_1RE0LD_1RB1LF_1RA1LC_---0LG_0LE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_275_06 : ~halts (TM_from_str "1RB0LD_0LC1LC_1LE0RD_1LB1RF_1LA1RC_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RC_1RE0LD_1RB1LF_1RA1LC_0LG1LE_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_07 : ~halts (TM_from_str "1RB0LD_0LC1LD_0LD1LC_1RE1LB_0LE0RF_1RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_0RD1RC_1LE1RB_0RE0LF_1LA1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_08 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LD1LC_1RE1LF_1RE0RA_---1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0RD1RC_1LE1RF_1LE0LA_---1RG_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_09 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LD1LC_1RE1LF_1RE0RA_---1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0RD1RC_1LE1RF_1LE0LA_---1RG_1LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_10 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RE1LA_1LG0LB_1RF0RA_1RC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LE1RA_1RG0RB_1LF0LA_1LC---_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_11 : ~halts (TM_from_str "1RB0LD_0LC1RD_---1LD_1LE0LC_0RF1RG_1LA0LF_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_---1RD_1RE0RC_0LF1LG_1RA0RF_1LF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_12 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LA1LD_1LB1RE_0RG1RF_1LA0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1RA1RD_1RB1LE_0LG1LF_1RA0LB_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_13 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LA1RC_0RE0LF_1LF1RG_1LC0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1RA1LC_0LE0RF_1RF1LG_1RC0LD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_14 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LE1LD_1LA0LA_1RG1RF_1RE---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0RE1RD_1RA0RA_1LG1LF_1LE---_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_275_15 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA1LD_1LC0RF_0RA0RB_1RA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RA1RD_1RC0LF_0LA0LB_1LA1LG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_275_16 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA1LD_1LC0RF_1LF0RB_1RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RA1RD_1RC0LF_1RF0LB_1LA1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_17 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RC_1LA0LC_0RB0RF_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD0LC_1RA0RC_0LB0LF_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_18 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RB0RD_0LE0RF_0RF1LD_1LG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_1LB0LD_0RE0LF_0LF1RD_1RG1LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_19 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RF0RD_1LE0LB_1LA---_0RG1RB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_1LF0LD_1RE0RB_1RA---_0LG1LB_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_20 : ~halts (TM_from_str "1RB0LD_0LC1RG_---1RD_1LE1LG_0RB0LF_1LD0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_---1LD_1RE1RG_0LB0RF_1RD0LG_0LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_21 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LD1LC_1LE1RB_1RF0LA_---0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0RD1RC_1RE1LB_1LF0RA_---0LG_0LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_22 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LA_1LE1RG_1LB0LF_1LD0RF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD0RA_1RE1LG_1RB0RF_1RD0LF_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_23 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1LE_1LC1RC_0LF0LE_1RF0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1RE_1RC1LC_0RF0RE_1LF0LG_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_24 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_1LE1LD_1RF0RD_0RA0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LG_1RE1RD_1LF0LD_0LA0RF_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
