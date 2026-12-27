(* CTL7D_2633.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2633) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LE_1LA0LG_1RF1LA_1LC1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RE_1RA0RG_1LF1RA_1RC1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RC0LD_0LA1LB_1RF1RE_1RB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LC0RD_0RA1RB_1LF1LE_1LB0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE0RE_1RF1RB_0LF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE0LE_1LF1LB_0RF1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_0LD1RA_0RF0RG_1RD1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_0RD1LA_0LF0LG_1LD1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LA_1RE0RC_1RF0RA_1RG---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RA_1LE0LC_1LF0LA_1LG---_1RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_0RE1LD_1RA0RF_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_0LE1RD_1LA0LF_1LC0RA_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_06 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0LB_1RE0LA_0RB0RF_1RG---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD0RB_1LE0RA_0LB0LF_1LG---_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_07 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RC1LD_---1RE_1RF0RE_1LF0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1LC1RD_---1LE_1LF0LE_1RF0RG_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_08 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD0LB_0RE0RC_0RF0RE_1RA---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD0RB_0LE0LC_0LF0LE_1LA---_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1LB1RE_0RD1RF_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1RB1LE_0LD1LF_0LA0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE1RD_0RA1LD_1RC0LB_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE1LD_0LA1RD_1LC0RB_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG1LD_1LE1LA_1LA0RG_1LC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG1RD_1RE1RA_1RA0LG_1RC1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_12 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0LB1RE_0RG0RF_1RA0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0RB1LE_0LG0LF_1LA0LB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_13 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RD0LB_1RE0RB_0RG0RF_1LB0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LD0RB_1LE0LB_0LG0LF_1RB0LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_14 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LD1LD_0RE0RA_1LA1RF_0RB0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_0RD1RD_0LE0LA_1RA1LF_0LB0LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2633_15 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_0RF0RE_1LB1RB_---0RG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_0LF0LE_1RB1LB_---0LG_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_16 : ~halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1RE1LG_1LF0RB_1RA1RF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_---0RD_1LE1RG_1RF0LB_1LA1LF_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_17 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD0RG_0LE0LD_0RF0LA_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RD0LG_0RE0RD_0LF0RA_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_18 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_1RB0RE_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE0LF_1LB0LE_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2633_19 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RF_1RB0RE_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE1LF_1LB0LE_0LG0RF_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_20 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1RC1LC_0RA1LF_1RG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_1LC1RC_0LA1RF_1LG1LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_21 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LA_1LE0LF_1RB0LD_0LG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RA_1RE0RF_1LB0RD_0RG1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RG_0LE0LD_1LA1RE_1RB---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LG_0RE0RD_1RA1LE_1LB---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2633_23 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0RC_1LE1RC_0LF1LB_1LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD0LC_1RE1LC_0RF1RB_1RA0RE_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2633_24 : ~halts (TM_from_str "1RB0LC_1RC1LA_1RD0RE_1RE---_1LF1RG_0LG0LE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RA_1LD0LE_1LE---_1RF1LG_0RG0RE_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
