(* CTL7D_6050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6050) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_00 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LG0LD_0RA0LC_1RA1LF_0LB---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0RG0RD_0LA0RC_1LA1RF_0RB---_0LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1RA0LF_1LG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RE_1LA0RF_1RG0RD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_0LC0LB_1LA0RG_0RA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_0RC0RB_1RA0LG_0LA1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_03 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RC_1LF0LE_0RB1RE_0LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0LC_1RF0RE_0LB1LE_0RD1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LE---_1RF1LE_---0LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RE---_1LF1RE_---0RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_05 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RA_1LF0RA_1LC0RC_0LC1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LA_1RF0LA_1RC0LC_0RC1RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_06 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0LC_1RA0LC_0RF---_0LA0RD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0RC_1LA0RC_0LF---_0RA0LD_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_07 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD1RA_1LE0LD_1RA0LD_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1LD1LA_1RE0RD_1LA0RD_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_08 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RE1RD_1LB0LF_0RA---_1RE0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_0LE1LD_1RB0RF_0LA---_1LE0RG_0RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_09 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RF_1LE1LC_0LE1RA_1LF0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LF_1RE1RC_0RE1LA_1RF0LG_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_10 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0RF_0LE1LG_0LF1LC_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0LF_0RE1RG_0RF1RC_1LA0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_11 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RE_1LE0LF_0RA0LD_0LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LE_1RE0RF_0LA0RD_0RB1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LG_0LB1LB_1RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE1RG_0RB1RB_1LG1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE1LD_1LB0LD_0RF---_0RG0LE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE1RD_1RB0RD_0LF---_0LG0RE_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_14 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE0LD_0LC---_1RA0LG_1LC0RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE0RD_0RC---_1LA0RG_1RC0LA_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0LE1LG_1LF1RF_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_0RE1RG_1RF1LF_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RE1RB_0RB1LE_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LE1LB_0LB1RE_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_1LE1LG_1LF---_1LA0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LG0RD_1RE1RG_1RF---_1RA0LA_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LE1LG_1LF---_1LA0RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RE1RG_1RF---_1RA0LA_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_19 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RF0LD_1LE0LC_0LB0LG_1RA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LF0RD_1RE0RC_0RB0RG_1LA0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_20 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RF0LD_1LE0LC_0LB1LG_1RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LF0RD_1RE0RC_0RB1RG_1LA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_21 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RF_1LD1LE_0LE1RA_0RB0RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LF_1RD1RE_0RE1LA_0LB0LG_0LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_22 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RG_1LD1LE_0LE1RA_0RB0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD0LG_1RD1RE_0RE1LA_0LB0LF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_23 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD1RA_1LE1RB_1RF---_1RD1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD1LA_1RE1LB_1LF---_1LD1RF_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6050_24 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_1LE1RA_1LA0LE_0LB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LG_1RE1LA_1RA0RE_0RB0RD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
