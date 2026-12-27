(* CTL7D_4319.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4319) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_00 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1LA_1LC1RD_1LF1RF_1LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1LD1RA_1RC1LD_1RF1LF_1RG0LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4319_01 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0LB_1RG0LF_1LA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0RB_1LG0RF_1RA0RF_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0RA_1LE1RA_1LF0LG_0LA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB0LA_1RE1LA_1RF0RG_0RA0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0RE_1LF1RA_1RB---_1LG1LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB0LE_1RF1LA_1LB---_1RG1RE_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_1RA0RA_0LF---_0LG1LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_1LA0LA_0RF---_0RG1RF_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LB1RF_---1LC_1RC0RG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RB1LF_---1RC_1LC0LG_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_1LA1RF_1LC1RE_0LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RF_1RA1LF_1RC1LE_0RG0LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LG_0LE0RB_0LF0RF_0RA1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RG_0RE0LB_0RF0LF_0LA1RE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_08 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RE1LA_---1RA_0LB1RF_1LE1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0LE1RA_---1LA_0RB1LF_1RE1LG_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_09 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LB_1LG0RE_1RF1LC_1RD0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RB_1RG0LE_1LF1RC_1LD0LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RE1LD_1LA0LF_1RG0RF_0LA1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LE1RD_1RA0RF_1LG0LF_0RA1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG1LA_0RE0LE_0LF1RE_---1RB_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RG1RA_0LE0RE_0RF1LE_---1LB_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG1LA_0RE0LE_1LF1RE_---1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RG1RA_0LE0RE_1RF1LE_---1RA_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_13 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1RF0RG_1RB0RF_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE---_1LF0LG_1LB0LF_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1LE0RA_1LC0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA0RD_1RE0LA_1RC0RG_1LB0LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_15 : ~halts (TM_from_str "1RB0LD_0LC1LD_0RB1LC_0LE0RE_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_0LB1RC_0RE0LE_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_16 : ~halts (TM_from_str "1RB0LD_0LC1RF_0LD1LC_1RE1LD_0RA0LC_1RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_0RD1RC_1LE1RD_0LA0RC_1LG1LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_17 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LD1LC_0LE1LD_0RF0LE_0LG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_1RD1RC_0RE1RD_0LF0RE_0RG1LA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_18 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RA1LC_1RE1LD_---0RF_1RA0LA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LA1RC_1LE1RD_---0LF_1LA0RA_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_19 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD1RF_1LE1LE_0LA0LE_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1LD1LF_1RE1RE_0RA0RE_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_20 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0LG_1RE0LE_1RA1LF_0LC1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0RG_1LE0RE_1LA1RF_0RC1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_21 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RA_1LE0RE_0LA1LC_---1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LA_1RE0LE_0RA1RC_---1LG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_22 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE1LA_1LA1RD_1RG0RA_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_1RE1RA_1RA1LD_1LG0LA_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_23 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0RD_0RE1LD_1RF1LF_1LA0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0LD_0LE1RD_1LF1RF_1RA0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4319_24 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0RE1LG_1LF1RE_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0LE1RG_1RF1LE_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
