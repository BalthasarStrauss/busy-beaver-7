(* CTL7D_6999.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6999) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA1LD_1LC0LD_0RG1RA_1LB1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA1RD_1RC0RD_0LG1LA_1RB1LB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_01 : ~halts (TM_from_str "1RB0RF_0RC1RB_0RD0RG_0RE0LE_1LE1LA_0LA1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_0LD0LG_0LE0RE_1RE1RA_0RA1RB_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_02 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1RA_0RE1LD_0LC1RE_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1LA_0LE1RD_0RC1LE_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_03 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_1LE0LF_1RD---_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LG1RD_1RE0RF_1LD---_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_04 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0RE_0RE1RB_0LF0LA_1LG---_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD0LE_0LE1LB_0RF0RA_1RG---_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1RD_0LA1RG_1RF0LE_1LC---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD1LD_0RA1LG_1LF0RE_1RC---_0LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1RD_0LA1RG_1RF0LE_1RG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD1LD_0RA1LG_1LF0RE_1LG---_0LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6999_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LC1LD_0LE1LD_0RA0LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RC1RD_0RE1RD_0LA0RD_1LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6999_08 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_1LE1RD_1RG1RF_1RB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_1RE1LD_1LG1LF_1LB0LE_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_09 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RA_1RF0LE_---0LF_0RA0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1LA_1LF0RE_---0RF_0LA0RG_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6999_10 : ~halts (TM_from_str "1RB1LC_1LB1RA_---0LD_1LE0RF_1RF0LE_1LG0RD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LA_---0RD_1RE0LF_1LF0RE_1RG0LD_0LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_11 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RE1RD_0RF1LE_1LA0LF_1RC1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1LE1LD_0LF1RE_1RA0RF_1LC1RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_12 : ~halts (TM_from_str "1RB1LC_1RC0RC_1RD0LF_1RE1RB_1LA1RF_0RG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1LD0RF_1LE1LB_1RA1LF_0LG0RA_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RA_0LA0LE_1LA1RD_0RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LA_0RA0RE_1RA1LD_0LD0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6999_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD0RA_0RG1LE_---1LF_1LA1LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RD0LA_0LG1RE_---1RF_1RA1RG_0LE0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_15 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA1RF_0LA0LE_1RC0RA_1RC0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA1LF_0RA0RE_1LC0LA_1LC0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_16 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1RD_1RE0RA_1LA1RG_0LA0LD_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1LD_1LE0LA_1RA1LG_0RA0RD_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6999_17 : ~halts (TM_from_str "1RB1LF_1LB1RC_---1RD_1RE0LD_0LA0RG_1RG1LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_---1LD_1LE0RD_0RA0LG_1LG1RD_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6999_18 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1LE0RD_0LB1LA_1LA1LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1RE0LD_0RB1RA_1RA1RD_1RG0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_19 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1RD_1LF0RE_1LB1RD_1LA1LF_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1LD_1RF0LE_1RB1LD_1RA1RF_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_20 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD0RE_1LE1LB_0RA1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD0LE_1RE1RB_0LA1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LD1LE_1RD1LB_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RD1RE_1LD1RB_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_22 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD0RE_0RF1RA_0LG0LC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD0LE_0LF1LA_0RG0RC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_23 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_---1RA_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_---1LA_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6999_24 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE1LD_1RB0RB_1LF0RG_1LD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE1RD_1LB0LB_1RF0LG_1RD0RB_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
