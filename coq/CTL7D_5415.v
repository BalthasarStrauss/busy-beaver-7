(* CTL7D_5415.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5415) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RB_0RF1RE_1LA0LA_1LG---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LB_0LF1LE_1RA0RA_1RG---_1RG0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_01 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LD1LC_1LE1LB_0RA1RE_1RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0RD1RC_1RE1RB_0LA1LE_1LE0LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_02 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RE1LD_1LC0LC_0RG1RF_1RB0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_0LE1RD_1RC0RC_0LG1LF_1LB0LA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_03 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD1RF_1RE0RG_1LA---_1LB0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD1LF_1LE0LG_1RA---_1RB0RG_0LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_04 : ~halts (TM_from_str "1RB1LF_1LC0LC_---1RD_1RB0RE_0RF1RC_1LG1LF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_---1LD_1LB0LE_0LF1LC_1RG1RF_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_05 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_1LA1RE_1RF1RC_1RG0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_1RA1LE_1LF1LC_1LG0LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RG_1RB1LD_---0LA_1LG0LA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LG_1LB1RD_---0RA_1RG0RA_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_07 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LD0RE_0LA1LD_1RB1RC_1LA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RD0LE_0RA1RD_1LB1LC_1RA0LG_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_1RE1RF_1LB0LC_1RA0RC_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_1LE1LF_1RB0RC_1LA0LC_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_09 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD1RF_0LE0LE_---1LB_1RC0RG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1RD1LF_0RE0RE_---1RB_1LC0LG_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_10 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE1RD_1RC1RD_0LF0RD_---0LA_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE1LD_1LC1LD_0RF0LD_---0RA_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LE0LE_1RF1LA_1RA0RC_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RE0RE_1LF1RA_1LA0LC_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_12 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1LF1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1RF1RA_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5415_13 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0LF_1LB0RE_1LF1RC_0RC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD0RF_1RB0LE_1RF1LC_0LC0RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_14 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA1LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_15 : ~halts (TM_from_str "1RB1LG_1RC1RB_1RD0RA_1LE---_1LA0LF_1RF1LE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1LD0LA_1RE---_1RA0RF_1LF1RE_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_16 : ~halts (TM_from_str "1RB1RA_0LC0RE_0LF1LD_1LA1LF_---0LF_1RG1LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_0RF1RD_1RA1RF_---0RF_1LG1RC_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5415_17 : ~halts (TM_from_str "1RB1RA_0LC1LE_1LD0RB_0RA1LC_0RF0RG_---1RE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_1RD0LB_0LA1RC_0LF0LG_---1LE_0LB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_18 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0RF_0LE1RG_1LA1RF_1LF0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1LD0LF_0RE1LG_1RA1LF_1RF0RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_19 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RF_0LE1LF_1RA1RB_1LD0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1LF_0RE1RF_1LA1LB_1RD0LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_20 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1LD_1LE1LD_0RA1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RB1RD_1RE1RD_0LA1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_21 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1LD_1LE1LD_0RA1LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RB1RD_1RE1RD_0LA1RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_22 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LB_1LE1LD_0RA1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0RB_1RE1RD_0LA1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5415_23 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RD_1LE1LD_0RA1LF_0LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LD_1RE1RD_0LA1RF_0RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5415_24 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD1RE_0LC1LF_0RB0LF_0LF1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1RD1LE_0RC1RF_0LB0RF_0RF1RG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
