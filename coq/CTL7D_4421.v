(* CTL7D_4421.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4421) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_00 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_0RG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_0LG0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_01 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_1LG1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LC_0RA1RG_0RE0RF_0LD---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RC_0LA1LG_0LE0LF_0RD---_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RA1LD_0LE0LG_1LB---_0RD0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LA1RD_0RE0RG_1RB---_0LD0LF_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_04 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB0LC_---0LE_0LB0LF_0LB0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB0RC_---0RE_0RB0RF_0RB0RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA---_1RF1LE_0LD1RB_0RA0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA---_1LF1RE_0RD1LB_0LA0LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LB1LA_0RB1RE_1RD0LG_---1LB_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RB1RA_0LB1LE_1LD0RG_---1RB_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_07 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RG_1LE1RD_1LA0LE_0RC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LG_1RE1LD_1RA0RE_0LC1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RF_1LE---_0LA1LD_0RB0LA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD1LF_1RE---_0RA1RD_0LB0RA_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RF_1LE---_0RF1LD_1LG0LA_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD1LF_1RE---_0LF1RD_1RG0RA_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_10 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LE_1RE1LA_0RA1LC_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RE_1LE1RA_0LA1RC_1RE1LB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_11 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD1LC_1LA1LG_1LF0LC_---0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD1RC_1RA1RG_1RF0RC_---0LA_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_12 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD---_1LE1RG_0LE1LA_0LB1LB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RF_0LD---_1RE1LG_0RE1RA_0RB1RB_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_13 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA1RG_0LD0RE_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA1LG_0RD0LE_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LC_1LE0RG_1RA0LG_1RD1RE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD1RC_1RE0LG_1LA0RG_1LD1LE_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA1LD_1LE0LE_0RB0LD_1RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA1RD_1RE0RE_0LB0RD_1LG1LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4421_16 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LC0RD_1RA0LE_0LD1LD_1LG---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RC0LD_1LA0RE_0RD1RD_1RG---_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
