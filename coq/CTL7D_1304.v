(* CTL7D_1304.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1304) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_00 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LD1LC_1RE0LC_0RF---_0RA1RF_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RD1RC_1LE0RC_0LF---_0LA1LF_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_01 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0RB_1LE0LA_0LF0LE_---1LD_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0LD0LB_1RE0RA_0RF0RE_---1RD_0LD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_02 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LB0RA_1RA0LE_1LB1RF_1LF0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RB0LA_1LA0RE_1RB1LF_1RF0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_03 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LB0RA_1RA0LE_1LF1RE_1RC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RB0LA_1LA0RE_1RF1LE_1LC0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_04 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LB0RG_1RA1LE_0RF0LD_---0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RB0LG_1LA1RE_0LF0RD_---0RC_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_05 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RA_1LF1LE_---0LC_0LA0LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0LA_1RF1RE_---0RC_0RA0RG_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1304_06 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RB_0RG1LE_---0RF_0LA1LF_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0LB_0LG1RE_---0LF_0RA1RF_0RF1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_07 : ~halts (TM_from_str "1RB1LG_1RC1RE_0LD1LF_---1RE_1LC1RA_1LA0LB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_0RD1RF_---1LE_1RC1LA_1RA0RB_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_08 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0LC_1LA1LD_0RB0LF_---1LA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0RC_1RA1RD_0LB0RF_---1RA_1RE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_09 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0LF_0LA1LE_0LD0LC_---0RA_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0RF_0RA1RE_0RD0RC_---0LA_1RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_10 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_---0LE_1RA0LF_1LB1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_---0RE_1LA0RF_1RB1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_11 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LB0LE_1RA0LF_1LB0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_0RB0RE_1LA0RF_1RB0LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_12 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LE0LE_1RA0LF_1LB0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_0RE0RE_1LA0RF_1RB0LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_13 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_1LB0LE_1RA1LF_0RG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_1RB0RE_1LA1RF_0LG0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_14 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_1LD0LE_1RA0LF_1LB1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_1RD0RE_1LA0RF_1RB1LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_15 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_1RC0LE_1RA0LF_1LD1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_1LC0RE_1LA0RF_1RD1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_16 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_1RC0LE_1RA0LF_1LD1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LA_1LC0RE_1LA0RF_1RD1LF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_17 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RB_1LA0LC_1LF1LC_0LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LB_1RA0RC_1RF1RC_0RA0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_18 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RB_1LB0LC_1RF0LA_0RB1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LB_1RB0RC_1LF0RA_0LB1RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_19 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RD_1LA0LD_0LC0RF_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LD_1RA0RD_0RC0LF_1RC1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_20 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RF_---1LB_0RC0RD_1LF1RA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LF_---1RB_0LC0LD_1RF1LA_0LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_21 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RF_1LA0LE_0LC0LD_1RB---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LF_1RA0RE_0RC0RD_1LB---_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_22 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RG_---0LE_1RA0LF_1LB1RC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0LG_---0RE_1LA0RF_1RB1LC_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_23 : ~halts (TM_from_str "1RB1LG_1RC1RE_1RD0LG_1LB0RC_---1RF_1LC1RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1LD0RG_1RB0LC_---1LF_1RC1LB_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1304_24 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD0RA_1LB1RE_1LE0LF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD0LA_1RB1LE_1RE0RF_1LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
