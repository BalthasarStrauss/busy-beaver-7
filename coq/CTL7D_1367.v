(* CTL7D_1367.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1367) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_00 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0RG_1LE0RE_1RA0LB_1LB0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0LG_1RE0LE_1LA0RB_1RB0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_01 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0RG_1LE1RB_1LA0LE_1LE1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0LG_1RE1LB_1RA0RE_1RE1RB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_02 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1RB1LE_---1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1RC_1RE0LA_1LB1RE_---1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_03 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LG_0LE0RA_1LB1RE_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1RG_0RE0LA_1RB1LE_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_04 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LG_1LE0RA_1LB1RE_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1RG_1RE0LA_1RB1LE_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_05 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1RC_1RE0RA_1RF1LE_1RG1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1LC_1LE0LA_1LF1RE_1LG1RB_1RF---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_06 : ~halts (TM_from_str "1RB1RA_1RC0LG_0LD1LG_---0LE_1LG1RF_1LD0RA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0RD1RG_---0RE_1RG1LF_1RD0LA_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_07 : ~halts (TM_from_str "1RB1RA_1RC0LG_0LD1LG_0RE1LD_---0LF_1LG0RA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0RD1RG_0LE1RD_---0RF_1RG0LA_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_08 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0LC_1RE1RF_1LC1LE_---0RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0RC_1LE1LF_1RC1RE_---0LA_0LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_09 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0LC_1RE1RF_1LC1LE_---0RA_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0RC_1LE1LF_1RC1RE_---0LA_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_10 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RD_1RF0LE_---0LD_0RA1RF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LD_1LF0RE_---0RD_0LA1LF_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_11 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RD_1RF0LE_1RC1LE_---0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LD_1LF0RE_1LC1RE_---0LB_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_12 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RE_1LB0LD_0RF---_1RA0LD_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LE_1RB0RD_0LF---_1LA0RD_1LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_13 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RF_1LF0LE_---1LC_1RB0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LF_1RF0RE_---1RC_1LB0LG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_14 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RF_1RA0LE_1LB0LE_0RD---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LF_1LA0RE_1RB0RE_0LD---_1LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_15 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RD_1LG0LE_---0LF_0LG1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD1LD_1RG0RE_---0RF_0RG1RC_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_16 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RF_0LE0LD_1LB1RA_0RE---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD1LF_0RE0RD_1RB1LA_0LE---_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_17 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RF_0RA0LE_1RD0LC_1LE---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD1LF_0LA0RE_1LD0RC_1RE---_1LE0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_18 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD---_0RE0RD_1LF1LG_0LB1LA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1LD---_0LE0LD_1RF1RG_0RB1RA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_19 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD1LC_1RE0RA_0LF1LG_1RB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1LD1RC_1LE0LA_0RF1RG_1LB1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_20 : ~halts (TM_from_str "1RB1RA_1RC0RA_0RD0LC_1LE0RE_1LF1LF_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_0LD0RC_1RE0LE_1RF1RF_1LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_21 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RD_1RF0LE_0LD1LD_1RG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0LD_1LF0RE_0RD1RD_1LG0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_22 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LB_---0LE_1LA0LF_1LE0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RB_---0RE_1RA0RF_1RE0RG_1RE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RA_---0LE_0LG0LF_0LB0LC_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LA_---0RE_0RG0RF_0RB0RC_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1367_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1RG_1LA0RE_1RD0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1LG_1RA0LE_1LD0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
