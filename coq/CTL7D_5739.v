(* CTL7D_5739.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5739) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0RB0LA_0RF---_1LG0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LE_1LE1RD_0LB0RA_0LF---_1RG0LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_01 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LA1RD_0RB0LD_0LD0LF_0LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1RA1LD_0LB0RD_0RD0RF_0RG0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LF1RD_---1RE_1LA0LC_0RG0LB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RF1LD_---1LE_1RA0RC_0LG0RB_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_03 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_1LG1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_1RG1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RA0RD_0LA0RB_0LF1LD_1LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LA0LD_0RA0LB_0RF1RD_1RA0RG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1LD_1LA0RD_0RB1LF_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1RD_1RA0LD_0LB1RF_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RC0LB_1LA0RD_1RF1LF_1LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LC0RB_1RA0LD_1LF1RF_1RD0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RD1LC_1LD1LA_0RC0LF_0RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LD1RC_1RD1RA_0LC0RF_0LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LC_1LG1LA_0RF1LD_0RB1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1RC_1RG1RA_0LF1RD_0LB1LB_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_09 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1LF0LA_1RA0RG_0LD1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LC_1RF0RA_1LA0LG_0RD1RE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1LF_1RE0RC_1LC0RB_0LA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0LD1RF_1LE0LC_1RC0LB_0RA0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1LF1LE_---0RC_0RG1LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_1RF1RE_---0LC_0LG1RF_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1RD_0RF1LE_1LA1LC_0RG---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1LD_0LF1RE_1RA1RC_0LG---_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1RC_1LE1LA_0RD1LD_0LG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LD1LC_1RE1RA_0LD1RD_0RG0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LD1LC_1RE0LD_1RA0RG_0RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0RD1RC_1LE0RD_1LA0LG_0LA1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_15 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RD1RD_1RE0LB_1LF0RC_---0LG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RA_1LD1LD_1LE0RB_1RF0LC_---0RG_0LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_16 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LG0LD_0RE0LA_1LA0RE_0RD1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RG0RD_0LE0RA_1RA0LE_0LD1RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_17 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_0LE1RA_0RG0LF_1LE0LB_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_0RE1LA_0LG0RF_1RE0RB_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_18 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RF_1LE---_0LE1RA_1LF0RB_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0LF_1RE---_0RE1LA_1RF0LB_1LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_19 : ~halts (TM_from_str "1RB0LF_1LC---_0LG1LD_0RE0LC_0RF1RE_1LB0RC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RG1RD_0LE0RC_0LF1LE_1RB0LC_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_20 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_1LB1RE_1LF---_0RG0LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1LD_1RB1LE_1RF---_0LG0RA_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LA0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_22 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RF1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LF1RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE1RF_---0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LE1LF_---0RG_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5739_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE1LB_1LB0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE1RB_1RB0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
