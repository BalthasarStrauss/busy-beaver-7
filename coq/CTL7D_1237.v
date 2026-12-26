(* CTL7D_1237.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1237) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LF1LD_0RB1LE_---0RA_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RF1RD_0LB1RE_---0LA_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LF1RD_0RB1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RF1LD_0LB1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RF1RD_0RB1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LF1LD_0LB1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_04 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1LD0RC_1RA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1RD0LC_1LA0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1237_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1RF0RC_0LA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1LF0LC_0RA0RA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1237_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1RF0RC_0LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1LF0LC_0RA0LA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA0LB_0RA0RA_0LD0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA0RB_0LA0LA_0RD0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1237_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LA_1RF1RC_0RG0RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1RA_1LF1LC_0LG0LA_1RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LB_1LB0RA_0LD0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1RB_1RB0LA_0RD0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LC_0RA0RG_1RF1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1RC_0LA0LG_1LF1RG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LC_1LE1LD_1RA0LE_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD0RC_1RE1RD_1LA0RE_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD1LB_1RA0RA_0RD0LA_0LG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD1RB_1LA0LA_0LD0RA_0RG0RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD1LC_1RA1RF_0RG1LF_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD1RC_1LA1LF_0LG1RF_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD1LC_1RE1LF_0RF0LD_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD1RC_1LE1RF_0LF0RD_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_15 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LE1RD_0LF0LE_1RF0LD_0RB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RE1LD_0RF0RE_1LF0RD_0LB0LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_16 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LF0LD_0RA---_1LA0RB_1RG0LB_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RF0RD_0LA---_1RA0LB_1LG0RB_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_17 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LC_0RE0LG_1RA1RD_0LB0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD0RC_0LE0RG_1LA1LD_0RB0RF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1237_18 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RF0LD_1LA---_0RA1RG_1LB0LE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LF0RD_1RA---_0LA1LG_1RB0RE_0LC1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RF0RD_1LA1LD_1RA0RC_1RD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LF0LD_1RA1RD_1LA0LC_1LD1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1237_20 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RG0LD_1RA0LA_0RF---_0LC1RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LG0RD_1LA0RA_0LF---_0RC1LC_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_21 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1LC0LD_1RA0RB_0LG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_1RC0RD_1LA0LB_0RG0LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_22 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_0LC0LA_1RB0RB_0RF0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_0RC0RA_1LB0LB_0LF0LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_23 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_1LC0LC_1RA0RF_1RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_1RC0RC_1LA0LF_1LG1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1237_24 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1RD_0LF0RC_0RB1LD_1LG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1LD_0RF0LC_0LB1RD_1RG0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
