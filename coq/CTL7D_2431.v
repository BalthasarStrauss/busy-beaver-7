(* CTL7D_2431.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2431) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_0RA0LA_1RF0RD_---1RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_0LA0RA_1LF0LD_---1LG_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE0LD_0LC0RA_1RA---_1RG1LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE0RD_0RC0LA_1LA---_1LG1RC_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_02 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LA_1LE0LA_0LF0RD_1RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_0LD1RA_1RE0RA_0RF0LD_1LA1RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2431_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LA_1LA0LD_1RF0RE_1RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RA_1RA0RD_1LF0LE_1LA1LG_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1LC_1LE1LD_0RF0LG_0RA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0RD1RC_1RE1RD_0LF0RG_0LA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1RG1LE_0LG1LA_0RC0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LC_1LG1RE_0RG1RA_0LC0LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_06 : ~halts (TM_from_str "1RB0LD_0LC---_1LE0RD_0LE0RA_1RF1LD_0RG1LD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RE0LD_0RE0LA_1LF1RD_0LG1RD_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_07 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RA1LC_0LG1LA_0RF0RB_1LD0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LA1RC_0RG1RA_0LF0LB_1RD0LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_08 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RF_1LA0LA_1RA0RF_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LF_1RA0RA_1LA0LF_1LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_09 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD1RD_1RE0LG_1LF1RB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD1LD_1LE0RG_1RF1LB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_10 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0RA_1LE0LF_0LA1LB_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0LA_1RE0RF_0RA1RB_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_11 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RF_1LA0LE_1RF1LD_1RG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LF_1RA0RE_1LF1RD_1LG---_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_12 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1RB1RF_1LF1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1LB1LF_1RF1RG_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_13 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RG_1LA0LA_1RB1RF_0LD0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LG_1RA0RA_1LB1LF_0RD0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD---_1LE1LA_1LA1RD_1RG0RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD---_1RE1RA_1RA1LD_1LG0LA_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_15 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_---0RF_1RB0RG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_---0LF_1LB0LG_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_16 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RB_0LE1LF_---1RC_0LG0LA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LB_0RE1RF_---1LC_0RG0RA_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LE0RF_0LG1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RE0LF_0RG1LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_18 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RA_0LE1LA_1RF0RC_0LD---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LA_0RE1RA_1LF0LC_0RD---_0LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_19 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1RF_1LE0RF_0LA0LE_1LG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1LF_1RE0LF_0RA0RE_1RG---_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2431_20 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RA0LB_1RC0RE_1RD---_1RG1LB_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LA0RB_1LC0LE_1LD---_1LG1RB_1LF1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_21 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RE1LA_1RC1LD_1LA0RF_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LE1RA_1LC1RD_1RA0LF_0LG1RF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_1LA1RC_1RB0RF_0RD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD0RC_1RA1LC_1LB0LF_0LD1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_23 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA1LD_0LC1LA_0RF1RB_0RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LA1RD_0RC1RA_0LF1LB_0LG1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2431_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RG0RA_0LE0LE_1LA1RG_1RC---_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LG0LA_0RE0RE_1RA1LG_1LC---_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
