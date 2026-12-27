(* CTL7D_3835.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3835) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_00 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF1LD_1RD1RE_1RG0RB_1RB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RF1RD_1LD1LE_1LG0LB_1LB0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0RA_0LE0RE_1RF0LF_1RG1LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0LA_0RE0LE_1LF0RF_1LG1RC_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0RD_0LE1LD_1RF0LF_1RG1LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0LD_0RE1RD_1LF0RF_1LG1RC_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_03 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE0LD_0LB1LC_---0RF_1RA1RF_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE0RD_0RB1RC_---0LF_1LA1LF_0RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RF1LD_1LA0LC_0RA1RF_0RG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LF1RD_1RA0RC_0LA1LF_0LG1LB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_05 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA1RF_0LE0LB_1RE0RC_0RB0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA1LF_0RE0RB_1LE0LC_0LB0LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RA_0LC0LE_1LC1LF_0LG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LA_0RC0RE_1RC1RF_0RG0RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RG_0RB1LC_1RF0LC_1RB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LG_0LB1RC_1LF0RC_1LB1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RA_1LE0LG_1RC1LF_0LD1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LA_1RE0RG_1LC1RF_0RD1RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA---_1LE0LB_0LF0LC_0RA1RD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA---_1RE0RB_0RF0RC_0LA1LD_0RC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1LB0LE_1LB0LF_---0LB_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LC_1RB0RE_1RB0RF_---0RB_1RD1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_1LA1LE_1LF0LA_1RB1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_1RA1RE_1RF0RA_1LB1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0LC_1RE1RG_1RF0RA_0LB0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0RC_1LE1LG_1LF0LA_0RB0LA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_13 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_1LF1RF_1RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_1RF1LF_1LG0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_14 : ~halts (TM_from_str "1RB1LD_1RC1RA_1RD1RF_1LB1LE_1LA0LA_0RG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1LD1LF_1RB1RE_1RA0RA_0LG0LC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_15 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_0RG0LE_1RA0LD_1RC0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LD_0LG0RE_1LA0RD_1LC0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_1LF0LA_0LB---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_1RF0RA_0RB---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_17 : ~halts (TM_from_str "1RB1LE_0LC---_1LG1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RG1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_18 : ~halts (TM_from_str "1RB1LE_0LC---_1RB1RD_1LA1RF_1LF0LA_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LB1LD_1RA1LF_1RF0RA_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_19 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RF1RD_1LA0RC_1LB0LD_1RD---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_0LF1LD_1RA0LC_1RB0RD_1LD---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_20 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RD1LB_1LE---_0LF0LE_1RF0RA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1LD1RB_1RE---_0RF0RE_1LF0LA_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA1RD_1LF1RG_0RA1RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA1LD_1RF1LG_0LA1LA_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_22 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RF_0LB1LG_0RF0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LF_0RB1RG_0LF0RB_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_23 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RG_1LA0RE_1LF0LF_0LA0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LG_1RA0LE_1RF0RF_0RA0LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3835_24 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1RA0LF_1LG0LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1LA0RF_1RG0RB_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
