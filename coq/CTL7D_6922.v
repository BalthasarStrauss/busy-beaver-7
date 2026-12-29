(* CTL7D_6922.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6922) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6922_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LG0LD_0LE0LD_1RF---_0RF1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RG0RD_0RE0RD_1LF---_0LF1LC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_01 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0LD_1RD0RB_0RG1LA_0LC---_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0RD_1LD0LB_0LG1RA_0RC---_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_02 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LE0LD_1RE---_1RF1LA_1LB0RB_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RE0RD_1LE---_1LF1RA_1RB0LB_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_0RB---_1LG1RF_1LF0RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LE0RD_0LB---_1RG1LF_1RF0LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_04 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RG_0RE1RF_1LF0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LG_0LE1LF_1RF0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_05 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_1RE---_0RE1RF_1LF0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_1LE---_0LE1LF_1RF0RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6922_06 : ~halts (TM_from_str "1RB0LA_1LC1RA_1LG1RD_---1RE_0RF0RG_0LG0RB_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1RG1LD_---1LE_0LF0LG_0RG0LB_1LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_1LD1RC_1RA1LF_1LG1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_1RD1LC_1LA1RF_1RG1RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_08 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD0RE_1RE0RG_1LA1RA_0LB1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD0LE_1LE0LG_1RA1LA_0RB1RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_09 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6922_10 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RG_1LD1RB_0RF1RD_0LG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LG_1RD1LB_0LF1LD_0RG0LB_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_11 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1RC_1RF0LE_0LD0LC_1RG0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1LC_1LF0RE_0RD0RC_1LG0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1RE0RF_1LA1LF_0RG1LA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD---_1LE0LF_1RA1RF_0LG1RA_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_13 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RC_0LE1RF_1RB1LA_0RA0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LC_0RE1LF_1LB1RA_0LA0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_14 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RG0RD_1RE1LA_1RF---_1RG0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1LG0LD_1LE1RA_1LF---_1LG0LA_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_15 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD1RG_0RE0RA_1LF0LE_0RA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_1RD1LG_0LE0LA_1RF0RE_0LA0LC_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6922_16 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LC_1RE0LA_1RF---_1LA1RD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD0RC_1LE0RA_1LF---_1RA1LD_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6922_17 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD0LB_0RA1RE_1RD0RF_0RG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD0RB_0LA1LE_1LD0LF_0LG0RC_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6922_18 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD0LB_0RA1RE_1RD0RF_1RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD0RB_0LA1LE_1LD0LF_1LG0RC_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_19 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC0LB_0RB0RF_0RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC0RB_0LB0LF_0LA1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_20 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC0LG_1RF0RF_0RA---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC0RG_1LF0LF_0LA---_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_21 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD0LD_0LE0RE_1LA0LG_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD0RD_0RE0LE_1RA0RG_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6922_22 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RB_1LE0RC_0LF0LD_0LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LB_1RE0LC_0RF0RD_0RG1RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6922_23 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LB1RD_---1RE_1RF0LA_0RG0RF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RB1LD_---1LE_1LF0RA_0LG0LF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6922_24 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LG_0RE0RA_1LA---_1LG1LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0RG_0LE0LA_1RA---_1RG1RF_0RA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
