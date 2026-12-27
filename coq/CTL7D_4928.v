(* CTL7D_4928.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4928) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_00 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD0LA_0RE1RF_1LA1RD_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1LD0RA_0LE1LF_1RA1LD_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_01 : ~halts (TM_from_str "1RB1LC_1LC0LB_1RE1LD_1LA0LG_---0RF_1LG1RF_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1LE1RD_1RA0RG_---0LF_1RG1LF_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_02 : ~halts (TM_from_str "1RB1LC_1LC0LG_1LE1LD_1LB0RE_1RF1LE_---1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1RE1RD_1RB0LE_1LF1RE_---1LD_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_03 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RE1LD_1LB0RE_1RF1LE_---1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1LE1RD_1RB0LE_1LF1RE_---1LD_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_04 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RF0LD_0RE---_1LA0LF_1LE0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LF0RD_0LE---_1RA0RF_1RE0LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RE0LD_1LA0LG_1RA0LF_1RG---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0LE0RD_1RA0RG_1LA0RF_1LG---_0LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA1LD_0LC1LF_0RD1RB_1LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LA1RD_0RC1RF_0LD1LB_1RA0RG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_07 : ~halts (TM_from_str "1RB1LC_1LC1RB_---1RD_0RB1LE_1LG1LF_1RC0LE_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_---1LD_0LB1RE_1RG1RF_1LC0RE_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RG_1RF0LE_1LD0LD_1LD0RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD1LG_1LF0RE_1RD0RD_1RD0LC_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD---_1LE0LD_1LF1LD_1RB1LA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0LD---_1RE0RD_1RF1RD_1LB1RA_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_10 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_0LE0LA_0RC0RA_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_0RE0RA_0LC0LA_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_11 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_0LE0LA_1RE0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_0RE0RA_1LE0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_12 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RF_1LE0LA_1RB0RC_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LF_1RE0RA_1LB0LC_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_13 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RA1LC_---0LE_1RF0LF_0RB1LD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RG_1LA1RC_---0RE_1LF0RF_0LB1RD_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_14 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB1RF_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB1LF_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_15 : ~halts (TM_from_str "1RB1LD_0LC0RE_---1LD_1LA0LA_0RE1RF_1LA1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_---1RD_1RA0RA_0LE1LF_1RA1LG_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_16 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RE_1RF0LG_---1RD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LE_1LF0RG_---1LD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_17 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RC1LA_1LG0RE_1RF1LE_---1RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_1LC1RA_1RG0LE_1LF1RE_---1LD_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_18 : ~halts (TM_from_str "1RB1LD_0LC1RE_---0LD_1LA1RF_1RA0RC_0RG0LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_---0RD_1RA1LF_1LA0LC_0LG0RC_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_19 : ~halts (TM_from_str "1RB1LD_0LC1RE_---1RD_1LA0LA_0RB0RF_1RG1LF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_---1LD_1RA0RA_0LB0LF_1LG1RF_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_20 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RC_1LE0LA_1RB1RE_1RG0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA1LC_1RE0RA_1LB1LE_1LG0LC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_21 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RE1LD_0LE0LG_0RB0LE_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1LE1RD_0RE0RG_0LB0RE_1RC1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_22 : ~halts (TM_from_str "1RB1LD_0LC1RG_0LD1LC_1RE1LF_0RA0RA_---0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_0RD1RC_1LE1RF_0LA0LA_---0RA_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_23 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LE_1LE0LA_1RF0LD_0RG0RE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RE_1RE0RA_1LF0RD_0LG0LE_0RA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4928_24 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RF1RA_---0RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LF1LA_---0LG_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
