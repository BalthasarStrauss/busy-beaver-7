(* CTL7D_631.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 631) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_00 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE0LC_1RF0LC_1RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE0RC_1LF0RC_1LG0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_01 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1RC_0LE0RA_1LA0LF_1LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1LC_0RE0LA_1RA0RF_1RE0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_02 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD1LC_0RE0LF_1LF1RF_1RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD1RC_0LE0RF_1RF1LF_1LA0RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_03 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD1LC_0RE0LF_1LF1RF_1RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD1RC_0LE0RF_1RF1LF_1LA1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_04 : ~halts (TM_from_str "1RB0RE_0LB1RC_1LD0RG_1LF0RA_1LD0LC_1LA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1LC_1RD0LG_1RF0LA_1RD0RC_1RA0RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_05 : ~halts (TM_from_str "1RB0RE_0LB1RC_1LD0RG_1LF0RA_1LD0LE_1LA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1LC_1RD0LG_1RF0LA_1RD0RE_1RA0RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_06 : ~halts (TM_from_str "1RB0RE_0LC---_0LD1LD_1RA0LA_1LF1RF_1LC0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RD1RD_1LA0RA_1RF1LF_1RC0LG_1LE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_07 : ~halts (TM_from_str "1RB0RE_0LC---_0LE1LD_1LC0LA_1RF0LF_1RG1RD_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RE1RD_1RC0RA_1LF0RF_1LG1LD_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_08 : ~halts (TM_from_str "1RB0RE_0LC---_0LF1LD_0RE0RF_1LC0LD_1RG0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RF1RD_0LE0LF_1RC0RD_1LG0RG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_09 : ~halts (TM_from_str "1RB0RE_0LC---_0LG1RD_0RE0LF_1LF1RG_1LD0LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RG1LD_0LE0RF_1RF1LG_1RD0RC_1RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_10 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_1RE1LD_1RF0RG_0RC1RA_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RE0RD_1LE1RD_1LF0LG_0LC1LA_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_11 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1LC1LF_1RA1RG_1LA1LD_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LA0RD_1RC1RF_1LA1LG_1RA1RD_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_12 : ~halts (TM_from_str "1RB0RE_0LC---_1RA1LD_1LC0LD_1RF1LC_0RG1RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LA1RD_1RC0RD_1LF1RC_0LG1LC_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_631_13 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1RF0LE_0LB0LC_0RG1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_1LF0RE_0RB0RC_0LG1LG_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_631_14 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1RF0LE_1RB0LC_0RG1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_1LF0RE_1LB0RC_0LG1LG_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_15 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1LD_0LB1LB_1RE1RF_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE1RD_0RB1RB_1LE1LF_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_16 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1LD_1RD1LB_1RE1RF_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE1RD_1LD1RB_1LE1LF_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_17 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LE0RD_1LB0RA_1LF0LG_1RD0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1RE0LD_1RB0LA_1RF0RG_1LD0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_18 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LF1LD_1RA1LB_1RF0LG_1RA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1RF1RD_1LA1RB_1LF0RG_1LA1LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_19 : ~halts (TM_from_str "1RB0RE_0LC0LE_---1LD_0LE1LD_1RF0LF_1RG1LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_---1RD_0RE1RD_1LF0RF_1LG1RB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_20 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LB_1RA0LD_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_0RD1RC_1LE0RB_1LA0RD_1LA1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_631_21 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_1LB0LB_0RA1RE_0LG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LE1RD_1RB0RB_0LA1LE_0RG1RD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_22 : ~halts (TM_from_str "1RB0RE_0LC0LG_---0RD_1LE0LA_1RF1LE_1RD1LB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_---0LD_1RE0RA_1LF1RE_1LD1RB_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_631_23 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RC1LD_1RA0LB_0RF1RA_1LF0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LC1RD_1LA0RB_0LF1LA_1RF0RB_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_631_24 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0RD_1LB0RA_1LF0LB_1RD0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE0LD_1RB0LA_1RF0RB_1LD0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
