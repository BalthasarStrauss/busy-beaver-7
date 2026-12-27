(* CTL7D_5985.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5985) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0RG_0RE0LC_---1RF_1LC1RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0LG_0LE0RC_---1LF_1RC1LE_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_0LE0LC_0RB1LD_0RG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_0RE0RC_0LB1RD_0LG1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_02 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_1LE0LG_0LF---_1RG0RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RF1RD_1RE0RG_0RF---_1LG0LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_03 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1LE0RD_1RF1LF_---1RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1RE0LD_1LF1RF_---1LG_1LC0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_04 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RD_0LE1RE_0RG0LF_1LE1LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LD_0RE1LE_0LG0RF_1RE1RG_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_05 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RE_0RB0LA_1RF1RB_---1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA1LE_0LB0RA_1LF1LB_---1RG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_06 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LC1RA_0LF1RB_0RF---_1LD0RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RC1LA_0RF1LB_0LF---_1RD0LG_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD0LC_1LA0LE_0RG1RF_1RC0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LD0RC_1RA0RE_0LG1LF_1LC0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_08 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1LF0LC_1LA0RA_1RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_1RF0RC_1RA0LA_1LG0LF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_09 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1RG0LC_1LF0RF_0RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_1LG0RC_1RF0LF_0LG---_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_10 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_1LF0RC_0RG1RC_0LA0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_1RF0LC_0LG1LC_0RA0LA_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD1RG_1RE0LB_1LF1RB_0RB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD1LG_1LE0RB_1RF1LB_0LB0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LA0LB_1LF0RA_0LG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LF_1RA0RB_1RF0LA_0RG0RB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0LG1RC_1RF1RA_0RB---_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_0RG1LC_1LF1LA_0LB---_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_1LG0LE_0RE1LA_1RG0LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA---_1RG0RE_0LE1RA_1LG0RB_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA---_1LF0LE_0RF1LA_1RB1RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA---_1RF0RE_0LF1RA_1LB1LA_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_16 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RG_---0LE_1LF1LE_0RC1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LG_---0RE_1RF1RE_0LC1LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_17 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LC1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RB_1LF1RC_0LF0LC_1LC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LB_1RF1LC_0RF0RC_1RC0RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_19 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RG1RD_1LA1RC_1LF0LE_0RD0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RA_1LG1LD_1RA1LC_1RF0RE_0LD0LC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_20 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LC_1RB1LA_0RB0LG_1RE0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1RC_1LB1RA_0LB0RG_1LE0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_21 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LA0RA_0LC0LG_1RF1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RA0LA_0RC0RG_1LF1LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_22 : ~halts (TM_from_str "1RB1LE_0RC1RC_0LD0RF_1LA1RD_0RD0LA_0LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_0RD0LF_1RA1LD_0LD0RA_0RE0LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_23 : ~halts (TM_from_str "1RB1LE_1LC0LG_1LD0LD_0RE0LC_1RF0RA_---1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1RD0RD_0LE0RC_1LF0LA_---1RB_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5985_24 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA0RC_1RF---_1LB0RF_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA0LC_1LF---_1RB0LF_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
