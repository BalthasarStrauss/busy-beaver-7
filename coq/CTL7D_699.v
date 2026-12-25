(* CTL7D_699.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 699) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_00 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LC_0RE0LD_1RC1RA_1RG1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RC_0LE0RD_1LC1LA_1LG1LF_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_01 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0LD_0RB1LG_1RA0RG_0LD1RE_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE0RD_0LB1RG_1LA0LG_0RD1LE_1LE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0LD_1LC0LD_0RA1LF_0LD0LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE0RD_1RC0RD_0LA1RF_0RD0RG_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_0LC1RG_1RA1LG_1RF0RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_0RC1LG_1LA1RG_1LF0LE_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_04 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1RE0LC_1LD0LG_1LD1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1LE0RC_1RD0RG_1RD1RF_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_05 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0RG_1LC0RE_0LA0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0LG_1RC0LE_0RA0LD_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0RG_1LC0RE_0LA0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0LG_1RC0LE_0RA0LD_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0RG_1LC1RA_0LA0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0LG_1RC1LA_0RA0LD_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_08 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0RG_1LC1RA_0LD0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0LG_1RC1LA_0RD0LD_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0RG_1LC1RA_0LD0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0LG_1RC1LA_0RD0LD_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_10 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_1LE1LC_1LC0LD_1RG0RC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_1RE1RC_1RC0RD_1LG0LC_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1RE1LC_0RA0LD_0LG1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1LE1RC_0LA0RD_0RG1LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_12 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1RE1LC_0RA0LD_1LC1RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1LE1RC_0LA0RD_1RC1LG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1RC_1LE0LG_0RA0LF_0LG1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LD1LC_1RE0RG_0LA0RF_0RG1RF_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RB0LG_1RA0LF_1LE1RC_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE0RD_0LB0RG_1LA0RF_1RE1LC_0RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_15 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_0LC0RF_0RA0LF_0LC1RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_0RC0LF_0LA0RF_0RC1LG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_16 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_1RE0LF_1RG1RA_1RC0LD_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_1LE0RF_1LG1LA_1LC0RD_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_17 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1RD_0LA0RC_1LF1LA_1LG0LF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE1LD_0RA0LC_1RF1RA_1RG0RF_1RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_18 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_1RE0LE_0LF1LF_1LG1RC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LG0RD_1LE0RE_0RF1RF_1RG1LC_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_19 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_1RE0LE_0LF1LF_1LG1RC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LG0RD_1LE0RE_0RF1RF_1RG1LC_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_20 : ~halts (TM_from_str "1RB0RF_1LC0LA_---0LD_1LE1LD_1RF0LG_1RB0RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---0RD_1RE1RD_1LF0RG_1LB0LE_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_21 : ~halts (TM_from_str "1RB0RF_1LC0LA_---0LD_1RE0LE_0RF1LC_1LG1RE_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---0RD_1LE0RE_0LF1RC_1RG1LE_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_22 : ~halts (TM_from_str "1RB0RF_1LC0LA_---0LD_1RE1RB_1LF0LG_0RE1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---0RD_1LE1LB_1RF0RG_0LE1RG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_23 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1LD_1LE0RB_1RA0LB_0RG1LE_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1RD_1RE0LB_1LA0RB_0LG1RE_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_699_24 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1LD_1LE1LD_1RA0LB_0RG1LE_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1RD_1RE1RD_1LA0RB_0LG1RE_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
