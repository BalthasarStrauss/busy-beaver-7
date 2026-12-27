(* CTL7D_2938.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2938) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_00 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LA_1LE0LA_1LA0LF_---1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0RA_1RE0RA_1RA0RF_---1RG_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_01 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_1RE1LF_1LA0LG_---0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_1LE1RF_1RA0RG_---0RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_02 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_0LD1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_0RD1RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LF_1LB0LD_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RF_1RB0RD_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RB1RE_1RF0LE_0RG1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RC0RA_0LB1LE_1LF0RE_0LG1RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD0RD_1LA0LF_0RA1RD_0RG1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0RD0LD_1RA0RF_0LA1LD_0LG1RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2938_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA0LG_0LC0RA_1LE1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0RF_1RA0RG_0RC0LA_1RE1RD_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_07 : ~halts (TM_from_str "1RB1LA_1LA0LC_---0LD_1RE0LB_1LF1LG_1LD0RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_---0RD_1LE0RB_1RF1RG_1RD0LG_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_08 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RA0LD_1RE0LE_0RF0LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LA0RD_1LE0RE_0LF0RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_09 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC0LF_0LF0RG_0RB---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC0RF_0RF0LG_0LB---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RB1LD_0RE1LC_---0LB_1RG0RE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1LB1RD_0LE1RC_---0RB_1LG0LE_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1RE0LF_1LA0RD_1LD0LB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_---1RD_1LE0RF_1RA0LD_1RD0RB_0LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_12 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LA0RC_0RD1RE_0RB1LF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1RA0LC_0LD1LE_0LB1RF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_13 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RE_1RA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_---1LD_1RE0RG_0LA0RA_0LA1RD_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---1RD_1LE0LG_0RA0LA_0RA1LD_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_15 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_0RF0LA_0RD0RA_1RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_0LF0RA_0LD0LA_1LG0RC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_16 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_0RF0LA_0RD0RA_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_0LF0RA_0LD0LA_1LG1LA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_17 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RF_1LE0RC_0LD1RA_0RG---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LF_1RE0LC_0RD1LA_0LG---_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_18 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD1RG_1LE1RA_1LF0LE_1LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD1LG_1RE1LA_1RF0RE_1RA0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_19 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RA_0LE0LG_1RA0LF_0RD1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LA_0RE0RG_1LA0RF_0LD1RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_20 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1LC_1RE0LA_1RF1RG_0LC---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1RC_1LE0RA_1LF1LG_0RC---_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2938_21 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RF_1RE0LA_0RG1LD_1LE0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LF_1LE0RA_0LG1RD_1RE0LB_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_22 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LE---_1LF0RA_0LG0RC_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RC_1RE---_1RF0LA_0RG0LC_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_23 : ~halts (TM_from_str "1RB1LB_0LC0LG_---1LD_1LE1RA_1LF0LD_1RG1RF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_---1RD_1RE1LA_1RF0RD_1LG1LF_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2938_24 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LD_1RA0LC_1RF0LE_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RD_1LA0RC_1LF0RE_0LG0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
