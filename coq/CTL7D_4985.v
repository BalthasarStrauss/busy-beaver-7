(* CTL7D_4985.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4985) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_00 : ~halts (TM_from_str "1RB1LD_1LC0RC_---0LD_1LE0LG_1RE1RF_1RA1LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_---0RD_1RE0RG_1LE1LF_1LA1RA_1LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_01 : ~halts (TM_from_str "1RB1LD_1LC0RC_---1RA_1RE1LA_0RA0LF_0LG1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_---1LA_1LE1RA_0LA0RF_0RG1RG_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_02 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RD1LC_0RF1LE_---0LC_1RB1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LD1RC_0LF1RE_---0RC_1LB1LG_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_03 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_0RF1RA_1RG0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_0LF1LA_1LG0LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_04 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_1RB1RF_1RG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_1LB1LF_1LG0LB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4985_05 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE0RA_1LC1LA_0RF0LD_---1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE0LA_1RC1RA_0LF0RD_---1LG_0LD1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0LF1LG_0RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0RF1RG_0LC0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1RE0LA_1RG1RA_0LB1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1LE0RA_1LG1LA_0RB1LE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_08 : ~halts (TM_from_str "1RB1LD_1LC1LB_---0LD_1RE0LA_0LF0LC_1LA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---0RD_1LE0RA_0RF0RC_1RA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_09 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LD0LB_1RE1LG_1RF0RF_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_1RD0RB_1LE1RG_1LF0LF_1RB0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LD0LC_1RA0LE_0LF0LD_1RG---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RD0RC_1LA0RE_0RF0RD_1LG---_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_11 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RD1LC_0RF1LE_---0LC_1RA1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LD1RC_0LF1RE_---0RC_1LA1LG_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LC0LA_0RB0RF_0RG0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_0RC0RA_0LB0LF_0LG0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1LD_1LE0RB_1LA1LE_1RD0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1RD_1RE0LB_1RA1RE_1LD0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_14 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1LD_1LE0LA_1RF0RB_1LA1RB_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---1RD_1RE0RA_1LF0LB_1RA1LB_0LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_15 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RG_0LA0RE_---0LF_1LC0RD_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LG_0RA0LE_---0RF_1RC0LD_1LF0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_16 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1RA_0LA0LE_0LF1LA_0RG---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1LA_0RA0RE_0RF1RA_0LG---_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RB_0LF0LA_0LF1LG_---1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LB_0RF0RA_0RF1RG_---1LA_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_18 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RB_0LF0LA_1RB1LG_---1RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LB_0RF0RA_1LB1RG_---1LE_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_19 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RC_1LA0LA_0RF1RE_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LC_1RA0RA_0LF1LE_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_20 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD1LF_1LE0RC_0LA1LG_0LB1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD1RF_1RE0LC_0RA1RG_0RB1LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_21 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD1RF_1LE0LE_0LA1RE_0RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD1LF_1RE0RE_0RA1LE_0LG0LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_22 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD1RF_1LE0LE_0LA1RE_1RG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD1LF_1RE0RE_0RA1LE_1LG0LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4985_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA1RE_1LG0RE_---1RF_1LA0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA1LE_1RG0LE_---1LF_1RA0LB_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4985_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RE_1LE0LA_1RF0LB_---0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LE_1RE0RA_1LF0RB_---0LG_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
