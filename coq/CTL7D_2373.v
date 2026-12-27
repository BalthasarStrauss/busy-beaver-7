(* CTL7D_2373.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2373) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_00 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LD_1LE1LC_1RA0LG_0RE0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RD_1RE1RC_1LA0RG_0LE0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_01 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1LG_1RE1RG_1RF0LA_1LG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1RG_1LE1LG_1LF0RA_1RG---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LD_1LE0RA_1LC1LE_1LG0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1RD_1RE0LA_1RC1RE_1RG0RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_---1LE_1LB0LB_0RB1RC_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LA_---1RE_1RB0RB_0LB1LC_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LC1LD_1RB1LE_1RF1LF_0LG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RC1RD_1LB1RE_1LF1RF_0RG0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_05 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RA_1LE0LD_1RB0LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0LA_1RE0RD_1LB0RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_06 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD1LE_1LB0LD_1RA1LF_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD1RE_1RB0RD_1LA1RF_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_07 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LB_1RE0LC_0RD1RF_0RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_0RD1RB_1LE0RC_0LD1LF_0LA1LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_08 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0LE_1LE1RA_1RG1LA_---0LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD0RE_1RE1LA_1LG1RA_---0RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_09 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD---_0RE1LE_1RF1RA_1LD0LF_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD---_0LE1RE_1LF1LA_1RD0RF_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_10 : ~halts (TM_from_str "1RB1RG_0LC---_0RF0RD_1LE0LC_1LF0LF_1RA0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF0LD_1RE0RC_1RF0RF_1LA0RE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_11 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF1RD_1LE---_1LB1LB_0RA1LA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF1LD_1RE---_1RB1RB_0LA1RA_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_12 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RG1RD_1RE1RA_1LF0RD_1LB0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LG1LD_1LE1LA_1RF0LD_1RB0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_13 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LC_0RE0LF_1LC---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RC_0LE0RF_1RC---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_14 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---1RB_1LC1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---1LB_1RC1LA_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2373_15 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RD0LD_1LE1LD_0RF0LA_---1LA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1LD0RD_1RE1RD_0LF0RA_---1RA_0LC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_16 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_17 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_18 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LA_0LE0LD_1RE0LF_0LD1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RA_0RE0RD_1LE0RF_0RD1RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_19 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD1LC_1RE0RA_1LF0RF_0LA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD1RC_1LE0LA_1RF0LF_0RA0RF_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_20 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0LF_1RE1LC_---1LC_1RA0RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0RF_1LE1RC_---1RC_1LA0LG_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_21 : ~halts (TM_from_str "1RB1RG_0RC1LA_0RD1RF_1LD1LE_1LB---_0RG0RF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_0LD1LF_1RD1RE_1RB---_0LG0LF_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_22 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_23 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2373_24 : ~halts (TM_from_str "1RB1RG_1LC---_1RA1LD_0LE0LE_1LF0LD_1RG1RC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA1RD_0RE0RE_1RF0RD_1LG1LC_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
