(* CTL7D_3433.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3433) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0LB_0LA0LF_1RF1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA0RB_0RA0RF_1LF1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LA1RF_1LA0LA_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LA_1RA1LF_1RA0RA_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RE_0RA1RE_1LA1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LE_0LA1LE_1RA1RF_0RA1RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RG_1RB0LA_0RF0LC_0LB1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LG_1LB0RA_0LF0RC_0RB1LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RG0LA_1LA1LC_1RB---_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_0LG0RA_1RA1RC_1LB---_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LE0LA_1LF1RE_0RF0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RE0RA_1RF1LE_0LF0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RG_1LE0RG_0LA1LF_0RB0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LG_1RE0LG_0RA1RF_0LB0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RF_---1LA_1LF0LG_0RB0LE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0RD0LF_---1RA_1RF0RG_0LB0RE_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LF_1RA1LE_1LC0LD_---1RG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RF_1LA1RE_1RC0RD_---1LG_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LE0RF_1LA1LF_0RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1LG_1RE0LF_1RA1RF_0LA0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_10 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0LA_1RE0RD_0LF0LG_1LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0RD0RA_1LE0LD_0RF0RG_1RA1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_11 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_0LE0LA_1RF0LA_1RB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_0RE0RA_1LF0RA_1LB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_12 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RE1RD_0RC0RE_1LA0LG_1RG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1LE1LD_0LC0LE_1RA0RG_1LG0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE---_1RC0RC_0LA0LG_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE---_1LC0LC_0RA0RG_1LG1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_14 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RD1LC_0RE1RD_1LF1RE_0RG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RA_1LD1RC_0LE1LD_1RF1LE_0LG1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3433_15 : ~halts (TM_from_str "1RB0LF_0LC1RA_---1LD_1LE0LG_0RA1LB_1LG0RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_---1RD_1RE0RG_0LA1RB_1RG0LA_1LB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_16 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1RD_0RE---_1LE1RF_1RG0LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1LD_0LE---_1RE1LF_1LG0RA_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_17 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_0LE1RE_0RB0RA_0LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_0RE1LE_0LB0LA_0RA1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_18 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE1RG_1LE0RA_1LB0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE1LG_1RE0LA_1RB0RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_19 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD---_1RE1RE_1LF0RG_1RE1LA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD---_1LE1LE_1RF0LG_1LE1RA_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_20 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1RB_1LE0LB_0LA0RD_1RD1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1RD1LB_1RE0RB_0RA0LD_1LD1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_21 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0RA_0LE1LC_1LA1LD_0LG---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD0LA_0RE1RC_1RA1RD_0RG---_0RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_22 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RG_1RE0RA_1RC0RF_1LC1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LG_1LE0LA_1LC0LF_1RC1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LF_1LE1LD_0RA1RA_1RE0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RF_1RE1RD_0LA1LA_1LE0RC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3433_24 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD0RD_1LE1RE_0RG1LA_1RC0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0RD0LD_1RE1LE_0LG1RA_1LC0RB_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
