(* CTL7D_1107.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1107) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1107_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1RA_1LC0LF_0RD0LF_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD1LA_1RC0RF_0LD0RF_1RA1RG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD1RB_1LD0RE_0LA0LF_1LG---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_0LD1LB_1RD0LE_0RA0RF_1RG---_0RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD---_1RA0RE_1RD0LF_1LE0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD---_1LA0LE_1LD0RF_1RE0RG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LA_1LA1LA_1RF0LD_0LC0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RA_1RA1RA_1LF0RD_0RC0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LD_1LA0LC_0RF---_1LD1LB_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RD_1RA0RC_0LF---_1RD1RB_1LF0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_0RA---_0LF1LA_1LG1LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_0LA---_0RF1RA_1RG1RC_0RA1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RC_1RA0LE_---0LF_1LG1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LC_1LA0RE_---0RF_1RG1RF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LB_1LA0LF_0RF---_1LD0LD_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1RB_1RA0RF_0LF---_1RD0RD_1LC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LF_0LA---_0LF0LD_1LA0RC_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1RF_0RA---_0RF0RD_1RA0LC_0LG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_1LA0LA_0LA1RG_1LF0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LF_1RA0RA_0RA1LG_1RF0LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_1LE0RA_1LA0LF_0LE1RD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_1RE0LA_1RA0RF_0RE1LD_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_1LE0RE_1LA0LF_0LE0RD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_1RE0LE_1RA0RF_0RE0LD_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RD_1LA1RB_1LF1LD_0LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LD_1RA1LB_1RF1RD_0RA0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1107_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RB_1RE1LF_1LA1RF_---0LA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1LB_1LE1RF_1RA1LF_---0RA_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_14 : ~halts (TM_from_str "1RB1LE_0RC1LA_0LD1RF_1LA0RA_0LA1LA_0RG0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0RD1LF_1RA0LA_0RA1RA_0LG0LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_15 : ~halts (TM_from_str "1RB1LE_0RC1LA_0LD1RF_1LA0RA_0LA1RG_0RG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0RD1LF_1RA0LA_0RA1LG_0LG0LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_16 : ~halts (TM_from_str "1RB1LE_0RC1LA_0RD1LC_1LA0LA_1LF0LG_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0LD1RC_1RA0RA_1RF0RG_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_17 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD---_1RD0LB_1RF0LG_0RA0RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD---_1LD0RB_1LF0RG_0LA0LE_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_18 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1LF_1LA0RA_0LA1LA_0RG0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1RF_1RA0LA_0RA1RA_0LG0LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_19 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD1RG_1RE1RD_1LA0RF_0LB0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0RD1LG_1LE1LD_1RA0LF_0RB0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_20 : ~halts (TM_from_str "1RB1LE_0RC1LB_0RD0LA_1RE0RF_0LF0LC_0LG1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0LD0RA_1LE0LF_0RF0RC_0RG1RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_21 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RC_0LF1LG_1LA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LC_0RF1RG_1RA0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1107_22 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RF_0LA0LG_0LB0RD_1RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LF_0RA0RG_0RB0LD_1LA1LB_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_23 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD1RC_1LA0RG_0LF0LG_1LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD1LC_1RA0LG_0RF0RG_1RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1107_24 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RE_1LA---_0LA0RF_1RG0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0RD0LE_1RA---_0RA0LF_1LG0RE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
