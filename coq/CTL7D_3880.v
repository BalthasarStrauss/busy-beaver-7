(* CTL7D_3880.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3880) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LF1LD_0RB0LE_---0RC_0LG0RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RF1RD_0LB0RE_---0LC_0RG0LA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_02 : ~halts (TM_from_str "1RB1LC_1RC1LC_0RD0LF_1LE0RG_0LB---_0LA1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RC_0LD0RF_1RE0LG_0RB---_0RA1RD_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_03 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LB0RE_0LA0LB_0LA0RF_1RG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RB0LE_0RA0RB_0RA0LF_1LG0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_04 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LF_1LE0RA_1RF0LC_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RF_1RE0LA_1LF0RC_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_05 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RG_0LA1LE_0RA0LF_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0LG_0RA1RE_0LA0RF_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RG_1LE1LD_1RE0RB_1RA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0LG_1RE1RD_1LE0LB_1LA0RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1LG_1LA1LE_1LD0RD_0RE1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD1RG_1RA1RE_1RD0LD_0LE1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_08 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB0LE_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB0RE_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_09 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_1LA0LE_1LG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_1RA0RE_1RG0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_10 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE1RG_0LC0RF_---1RC_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE1LG_0RC0LF_---1LC_0RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_11 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LA1LD_1LA0LA_0RG1RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RA1RD_1RA0RA_0LG1LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_12 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RB1LD_1LA0LA_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LB1RD_1RA0RA_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_13 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RB1LD_1LA0RF_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LB1RD_1RA0LF_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_14 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RC_0LE1LG_1LA0LE_0RC---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA1LC_0RE1RG_1RA0RE_0LC---_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_15 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LD1LC_1RE0LA_---1RF_1RA0RA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RD1RC_1LE0RA_---1LF_1LA0LA_1RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_16 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1LE0RA_0LA1RA_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1RE0LA_0RA1LA_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_17 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_0LA1RB_1LE1LF_1LG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_0RA1LB_1RE1RF_1RG---_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_18 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RF_1LA0LC_---1RD_1RG0LA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0LF_1RA0RC_---1LD_1LG0RA_0RG1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_19 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RD_1LE0LA_1LA1LF_1LA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD0LD_1RE0RA_1RA1RF_1RA0RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3880_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RA_0LD1LE_0LF0LC_1LG---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LA_0RD1RE_0RF0RC_1RG---_1LC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_21 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_1LE0RE_---1LF_1LA0LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_1RE0LE_---1RF_1RA0RF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_22 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RB_0LA1LE_1LF0LF_0RG0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA1LB_0RA1RE_1RF0RF_0LG0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_23 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0LE_1LC1RF_0RA1LE_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0RE_1RC1LF_0LA1RE_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3880_24 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC1RA_0RG0LE_1RB1LF_0RD0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC1LA_0LG0RE_1LB1RF_0LD0RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
