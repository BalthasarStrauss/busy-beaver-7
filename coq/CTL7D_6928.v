(* CTL7D_6928.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6928) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6928_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LG_1RE1RA_1RF1RC_1LC---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RG_1LE1LA_1LF1LC_1RC---_0RB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6928_01 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD---_1LE0RD_1LF0RE_1LA1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD---_1RE0LD_1RF0LE_1RA1RG_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_02 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD0LE_0RD1RA_1LF0LF_0RC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD0RE_0LD1LA_1RF0RF_0LC0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_03 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF0LC_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF0RC_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_04 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RE1LD_1RE1LA_1LE0RF_0RF1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LE1RD_1LE1RA_1RE0LF_0LF1LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_05 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0LC_0RE1LA_0RE1RF_0RB---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LD0RC_0LE1RA_0LE1LF_0LB---_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_06 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LB0LD_1RE0RE_0RE1RC_0RD1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RB0RD_1LE0LE_0LE1LC_0LD1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_07 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LB1RD_0RE0RD_0LB1LG_0LA---_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RB1LD_0LE0LD_0RB1RG_0RA---_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_0RE1LG_0RF1LA_0LD1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_0LE1RG_0LF1RA_0RD1LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LD1RC_0LF0RE_---0RF_1LA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RD1LC_0RF0LE_---0LF_1RA0RF_0LC0RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LE1LD_1LA---_1LF0RB_0LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RE1RD_1RA---_1RF0LB_0RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_11 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0LA1LC_0RB1RF_0LA0RE_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_0RA1RC_0LB1LF_0RA0LE_1RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_12 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD0LD_0LE0RA_1LF0LG_1RC1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_0LD0RD_0RE0LA_1RF0RG_1LC1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6928_13 : ~halts (TM_from_str "1RB0LG_1RC0LE_0RD1RG_1LA1RB_---0RF_1RD0RB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_0LD1LG_1RA1LB_---0LF_1LD0LB_0RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_14 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1RA_0LA1LE_1LC1LF_0LE0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD1LA_0RA1RE_1RC1RF_0RE0LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6928_15 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LE0RD_1LF0RE_1LA1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RE0LD_1RF0LE_1RA1RG_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RA_1RB0LE_---0LC_1LA1RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LA_1LB0RE_---0RC_1RA1LB_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_17 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_1LE0LG_1RA1LF_0LD1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD---_1RE0RG_1LA1RF_0RD1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6928_18 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0RF_1LE0LC_1LA0RD_1LC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0LF_1RE0RC_1RA0LD_1RC0LG_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_19 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD1LB_1RA---_0RF0RE_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0RD1RB_1LA---_0LF0LE_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_20 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1LE0LG_1RE1RF_1RA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RB_1RE0RG_1LE1LF_1LA0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_21 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE1LD_0LE---_1LF0LG_1RA0LC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE1RD_0RE---_1RF0RG_1LA0RC_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6928_22 : ~halts (TM_from_str "1RB0RA_1LC1LB_0RD0LB_0LA1RE_1RF0LF_---1RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RB_0LD0RB_0RA1LE_1LF0RF_---1LG_0LD1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_23 : ~halts (TM_from_str "1RB0RA_1RC0LA_0RD0LA_0LE0RE_1LF0LG_1RB1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_0LD0RA_0RE0LE_1RF0RG_1LB1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6928_24 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD0RD_0RA1LE_0LG0LF_1LC0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_0RD0LD_0LA1RE_0RG0RF_1RC0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
