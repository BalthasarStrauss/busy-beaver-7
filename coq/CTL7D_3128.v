(* CTL7D_3128.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3128) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LB_1RG0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RB_1LG0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LD_1RF0LG_---1LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RD_1LF0RG_---1RE_1RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3128_02 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA1RG_1RF0LE_0LB1LB_0RA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA1LG_1LF0RE_0RB1RB_0LA0LD_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LD_1RE0LC_0LF---_1RG1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RD_1LE0RC_0RF---_1LG1RF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LE_---0LC_1LF0LC_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RE_---0RC_1RF0RC_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0LG1LE_1LC0LF_0RD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_0RG1RE_1RC0RF_0LD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_06 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_1LE1RF_1RG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_1RE1LF_1LG0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RG_0RF0LE_0LD0LC_1RD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD1LG_0LF0RE_0RD0RC_1LD1LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD---_1RE0LG_0LE1RF_1LA0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD---_1LE0RG_0RE1LF_1RA0LA_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_09 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1LD_0RA---_0LF0RB_1LB0RF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RA1RD_0LA---_0RF0LB_1RB0LF_0LE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3128_10 : ~halts (TM_from_str "1RB1LE_0LC1RG_1RF0LD_0LE---_0RC1LA_0RA0LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_1LF0RD_0RE---_0LC1RA_0LA0RA_1LC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RE_0LA0RG_0RE1RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LE_0RA0LG_0LE1LA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0LA---_1RF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0RA---_1LF0RA_1RB1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LF_0RA0RC_0LA---_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0RF_0LA0LC_0RA---_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RA_0LA0LE_0RC0LF_0LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LA_0RA0RE_0LC0RF_0RD1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_15 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1LB0LF_1LG0LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1RB0RF_1RG0RB_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_16 : ~halts (TM_from_str "1RB1LE_0RC0RE_0LD1LA_1LA---_1LF1RB_1LG1LD_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_0RD1RA_1RA---_1RF1LB_1RG1RD_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_17 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RE_1RA0LB_1LA0RA_---0LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LE_1LA0RB_1RA0LA_---0RG_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_18 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0RD_1RE0RC_0LB0LG_1LE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0LD_1LE0LC_0RB0RG_1RE1RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_19 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RB_1LE0LF_1LG0RD_1LC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LB_1RE0RF_1RG0LD_1RC---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_20 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_1LA1LA_0LF0LD_1LB0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_1RA1RA_0RF0RD_1RB0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_1LA1LG_0LF0LD_1LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_1RA1RG_0RF0RD_1RA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_22 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_0LD0RA_1LC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_0RD0LA_1RC0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_23 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1RE1RD_1LA0LA_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1LE1LD_1RA0RA_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3128_24 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LE1RD_1LB1RC_1RF1LA_0RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_0RE1LD_1RB1LC_1LF1RA_0LG0LC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
