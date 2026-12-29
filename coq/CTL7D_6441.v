(* CTL7D_6441.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6441) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6441_00 : ~halts (TM_from_str "1RB1LC_1LC1LC_---0RD_1RE1RD_1LF1LB_0RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RC_---0LD_1LE1LD_1RF1RB_0LD0RG_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_0RB0LE_1LA1LF_1RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LB_0LB0RE_1RA1RF_1LC1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_02 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_0RB1RE_0LC1LF_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LB_0LB1LE_0RC1RF_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_03 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0RF_1RE0LB_1LE0LA_1RD1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0LF_1LE0RB_1RE0RA_1LD1RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_04 : ~halts (TM_from_str "1RB1LD_1LC1LA_0LF1RA_1LG1RE_0RB0RE_0LC1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0RF1LA_1RG1LE_0LB0LE_0RC1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6441_05 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA0LG_---0RE_1RF1RE_1LB1LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RA0RG_---0LE_1LF1LE_1RB1RA_0LE0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_1LE1LB_0RA0LF_---0LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RA_1RE1RB_0LA0RF_---0RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_07 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA---_1RE1RD_1LF0LA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA---_1LE1LD_1RF0RA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_1LC0LF_0LG0LA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA---_1RC0RF_0RG0RA_0LG0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_09 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0RB_0LD1RA_0RF0RE_0RG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0LB_0RD1LA_0LF0LE_0LG0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD0LE_0RE1LB_1LE0LA_0LG0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD0RE_0LE1RB_1RE0RA_0RG0LF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1LE0RF_0RB0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1RE0LF_0LB0LG_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_12 : ~halts (TM_from_str "1RB1LF_1LC0LB_0RF0RD_1LD1LE_1RC1LB_---0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_0LF0LD_1RD1RE_1LC1RB_---0LG_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_14 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RE_1RE0LD_0LA0RF_0RG0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LE_1LE0RD_0RA0LF_0LG0RA_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_15 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RC_0LG0RE_1LA1RF_1RE1LD_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LC_0RG0LE_1RA1LF_1LE1RD_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_16 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RB_---1LE_1RG0RA_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LB_---1RE_1LG0LA_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_17 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LA_1LE---_0LE1RA_0RC0RG_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RA_1RE---_0RE1LA_0LC0LG_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_18 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RG_1RE1RG_0LB---_1LB1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LG_1LE1LG_0RB---_1RB1RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_19 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1LF_0LD1RA_0RB1RF_0LA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1RF_0RD1LA_0LB1LF_0RA---_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6441_20 : ~halts (TM_from_str "1RB1LG_1RC1LA_0LD0RF_1RG0RE_1LF---_0LF1RD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0RD0LF_1LG0LE_1RF---_0RF1LD_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RC0LD_1LE0RC_1RA0LF_0LG1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LC0RD_1RE0LC_1LA0RF_0RG1RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_22 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RF1LD_0RA1LE_---0LF_1LG0LD_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LF1RD_0LA1RE_---0RF_1RG0RD_0RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6441_23 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LG_0RA0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RG_0LA0LB_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6441_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0LE1RE_1RF---_1LF1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0RE1LE_1LF---_1RF1RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
