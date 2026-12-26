(* CTL7D_1343.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1343) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_00 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_1LA0LF_1LD1RC_0LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LE_1RA0RF_1RD1LC_0RA0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_01 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD1LF_1RE0LG_0LA1LB_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD1RF_1LE0RG_0RA1RB_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_02 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD0RE_1LB1RG_1RF0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD0LE_1RB1LG_1LF0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_03 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RC1LD_---1RE_0RB0RE_1LF1LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_1LC1RD_---1LE_0LB0LE_1RF1RG_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1RE0LF_1RB1RB_0RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1LE0RF_1LB1LB_0LB0RG_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1RE0RE_0RF0LF_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1LE0LE_0LF0RF_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LE_0RC1LG_1RF0LF_1RD1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RE_0LC1RG_1LF0RF_1LD1LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LG_1RB0LE_1RD0LF_---0LB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RG_1LB0RE_1LD0RF_---0RB_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LG_1RE1LA_1RF1RB_1RC---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RG_1LE1RA_1LF1LB_1LC---_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LA_1LA1RF_0RG1RB_---0LA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RA_1RA1LF_0LG1LB_---0RA_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LF_1LE0LB_1RC1LE_---0LG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RF_1RE0RB_1LC1RE_---0RG_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB1LE_0RE1RF_---0RF_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0LB1RE_0LE1LF_---0LF_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LA_---0LE_0RG1RF_0LG0RC_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RA_---0RE_0LG1LF_0RG0LC_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RE1LA_0LC0RF_---1RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LE1RA_0RC0LF_---1LG_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1RA0RB_1RD0RF_1RG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RA_1LA0LB_1LD0LF_1LG0RD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_15 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LG_0RE0LD_1LB0LC_---0RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RG_0LE0RD_1RB0RC_---0LG_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_16 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LE_1LE1RB_1RF0LD_1LA0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RE_1RE1LB_1LF0RD_1RA0LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_17 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LE0LD_1LA1RD_1RE0RF_0LA0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RE0RD_1RA1LD_1LE0LF_0RA0LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_18 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LG1LD_1RB0RE_0RA0LF_1LA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_0RG1RD_1LB0LE_0LA0RF_1RA1RE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_19 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA0LD_1RE1LA_0LD---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA0RD_1LE1RA_0RD---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_20 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RG0LD_1LE1LA_1RC1RC_0RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LG0RD_1RE1RA_1LC1LC_0LA0LE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_21 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC1LF_---1RB_0RF1RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC1RF_---1LB_0LF1LG_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_22 : ~halts (TM_from_str "1RB1LD_0LC---_1RE0RD_1LC0LE_0RG1LF_1LA0LC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1LE0LD_1RC0RE_0LG1RF_1RA0RC_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_23 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB0LE_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB0RE_1RG0RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1343_24 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LC1LA_0RC0RE_1RG0LF_0LE1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1RC1RA_0LC0LE_1LG0RF_0RE1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
