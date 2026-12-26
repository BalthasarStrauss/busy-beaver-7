(* CTL7D_1515.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1515) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_00 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1RD_1RD0RE_1LF1RE_1LG1LB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---1LD_1LD0LE_1RF1LE_1RG1RB_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_01 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0LC0RE_1LB1RE_0LG0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0RC0LE_1RB1LE_0RG0RC_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LD1RC_1RE0RB_1LA1RG_0RD0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RD1LC_1LE0LB_1RA1LG_0LD0RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LC_0RE0LG_1RB0RF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RC_0LE0RG_1LB0LF_1LA1LB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RF0LD_1RE1LC_0RF---_1LA0LC_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LF0RD_1LE1RC_0LF---_1RA0RC_0LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_07 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1LE1LF_1RC0LA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1RE1RF_1LC0RA_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1RD1LF_1RE0LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1LD1RF_1LE0RA_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_09 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RA_1LA0RA_1LB1LF_1LE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1LA_1RA0LA_1RB1RF_1RE0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE0RG_1LF0LF_0RG0LE_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE0LG_1RF0RF_0LG0RE_0RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_0LE0RF_1LA1RC_1LD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_0RE0LF_1RA1LC_1RD0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LF0LE_1LG1LF_1LA0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RF0RE_1RG1RF_1RA0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RE0LE_1LG1LC_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LE0RE_1RG1RC_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1LC1RG_1LA1LA_1LC0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1RC1LG_1RA1RA_1RC0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RC_1RE0LB_1LB0RG_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LC_1LE0RB_1RB0LG_1RA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_16 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0LA_0RA0LE_0LC1RF_0RG---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0RA_0LA0RE_0RC1LF_0LG---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RF_0RA1RE_0RF---_1LG1RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LF_0LA1LE_0LF---_1RG1LD_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_18 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LB_1RE0RF_1LA1RC_0LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RB_1LE0LF_1RA1LC_0RA0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_19 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LB_1RE---_1LA1RE_1LE1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RB_1LE---_1RA1LE_1RE1RF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_20 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RE1LD_0RF1RE_0LG0LA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LE1RD_0LF1LE_0RG0RA_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_21 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RE_0RA1LC_0RB0LE_1RD---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LE_0LA1RC_0LB0RE_1LD---_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RA_0LE0LA_0LF1LE_1RB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LA_0RE0RA_0RF1RE_1LB1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_23 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RA_1RE1LF_0LD---_1LA0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LA_1LE1RF_0RD---_1RA0RD_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1515_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_---1LE_1LA0LF_1LB0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_---1RE_1RA0RF_1RB0RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
