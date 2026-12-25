(* CTL7D_496.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 496) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LF0RD_1RC0RE_1RF1RC_1LA0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RF0LD_1LC0LE_1LF1LC_1RA0RB_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA0RD_---1LE_0LF0LA_0RG0LE_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LA0LD_---1RE_0RF0RA_0LG0RE_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_03 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_0LB1LD_0LC1RF_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LE0RD_0RB1RD_0RC1LF_1LG---_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RE0LF_1RF1RE_1LA0LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---0RD_1LE0RF_1LF1LE_1RA0RB_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0RB_0RE1LD_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---0LB_0LE1RD_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1LA1RE_0RF1LG_0LD1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1RA1LE_0LF1RG_0RD1LG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RE0LD_0RF0RD_1LB1RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LE0RD_0LF0LD_1RB1LD_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_0RE1LA_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1LB_0LE1RA_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0LD_0RB1LA_1RF---_1LD1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE0RD_0LB1RA_1LF---_1RD1RF_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_0LC1RE_1RF0LA_0RA---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1RD_0RC1LE_1LF0RA_0LA---_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_0LC1RE_1RF0LA_0RD---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1RD_0RC1LE_1LF0RA_0LD---_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD1LB_0RF0LE_1LA---_1RB1RC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD1RB_0LF0RE_1RA---_1LB1LC_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD1LB_0RF0LE_1LA---_1RB1RC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD1RB_0LF0RE_1RA---_1LB1LC_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD1LB_0RF0LE_1LA---_1RB1RC_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD1RB_0LF0RE_1RA---_1LB1LC_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_15 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE0LD_1LA0LC_0RF---_1RD1RC_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE0RD_1RA0RC_0LF---_1LD1LC_0RD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_16 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0LD_0RB1LA_0RF---_1LA1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE0RD_0LB1RA_0LF---_1RA1RF_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_496_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RB_0LE1LA_1RF---_0RC1LD_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1LB_0RE1RA_1LF---_0LC1RD_1RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0RB_1LE1LA_0RC---_1LA1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LF0LB_1RE1RA_0LC---_1RA1RF_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LE0LA_1RB1RF_0RB1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_1RE0RA_1LB1LF_0LB1RG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LE0LA_1RB1RF_0RG1LD_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_1RE0RA_1LB1LF_0LG1RD_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0RD_1LF1LA_0RD0LA_1LG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0LD_1RF1RA_0LD0RA_1RG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA1LC_1RF1LA_1LG1RF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA1RC_1LF1RA_1RG1LF_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1RD_1LG1LB_0RF1LE_1LD1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1LD_1RG1RB_0LF1RE_1RD1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_496_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_1RE0LC_0RB0RF_0RD0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA1RD_1LE0RC_0LB0LF_0LD0LD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
