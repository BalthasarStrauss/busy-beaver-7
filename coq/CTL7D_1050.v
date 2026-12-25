(* CTL7D_1050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1050) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_00 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_1RA0LF_0LG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_1LA0RF_0RG0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_01 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD0LF_1RE0LA_1LA1RG_---1LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1LD0RF_1LE0RA_1RA1LG_---1RA_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1LC_1LE0LE_1LF0RA_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1LD1RC_1RE0RE_1RF0LA_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RA_0RE0LG_1LF1LC_0LA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1LD1LA_0LE0RG_1RF1RC_0RA0RD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0LA_1RE1LA_0RC1RF_0RG0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA0RA_1LE1RA_0LC1LF_0LG0RC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_05 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0LB_1RF0LE_1LB0LG_1LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA0RB_1LF0RE_1RB0RG_1RG1LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_06 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RA_0RF0LE_1LA1LG_---1RA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LA_0LF0RE_1RA1RG_---1LA_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RB_1LF1LE_1LB0LG_0RF0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LB_1RF1RE_1RB0RG_0LF0RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RF_0LA1LE_0RC1LA_1RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LF_0RA1RE_0LC1RA_1LG1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RB_0LF0RE_0RG1LF_0LA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LB_0RF0LE_0LG1RF_0RA---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RE_1RC0LA_0RF1RF_1RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LE_1LC0RA_0LF1LF_1LB0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RF_1RE0LD_1LF0RA_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LF_1LE0RD_1RF0LA_1LG0RF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RG_1RE0LD_1LF0RA_1RA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LG_1LE0RD_1RF0LA_1LA0RF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_13 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RB_1RE0LF_1LA1LE_1LG---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RC0LB_1LE0RF_1RA1RE_1RG---_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_14 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0LC_1RG0LE_1LD1LF_0RC1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0RC_1LG0RE_1RD1RF_0LC1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_15 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RD_0RG0LE_1LA1LF_1RE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0LD_0LG0RE_1RA1RF_1LE1RE_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_16 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RA_1LF1LE_0LD0RF_0RG0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD1LA_1RF1RE_0RD0LF_0LG0RC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_17 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RF_1LE0LA_0LB1LA_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD1LF_1RE0RA_0RB1RA_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_18 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA---_1LF1LA_1RF1LA_0RG0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA---_1RF1RA_1LF1RA_0LG0LG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_19 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RC_0LF0LE_0RD1LA_1LC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA0LC_0RF0RE_0LD1RA_1RC0RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_20 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LC1LA_0RE0LG_1RF1LE_---0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RC1RA_0LE0RG_1LF1RE_---0LD_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_21 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD---_0RB1LA_1RG0LF_0LE1LE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RD---_0LB1RA_1LG0RF_0RE1RE_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_22 : ~halts (TM_from_str "1RB1LD_1RC0RE_0RD---_1LE0LD_0LF0RA_1RA1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0LD---_1RE0RD_0RF0LA_1LA1RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_23 : ~halts (TM_from_str "1RB1LD_1RC0RE_0RD---_1LE1RG_0LF0RA_0LB0LA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0LD---_1RE1LG_0RF0LA_0RB0RA_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1050_24 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LE1LA_1RG0LF_1LA0LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RE1RA_1LG0RF_1RA0RE_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
