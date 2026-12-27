(* CTL7D_5487.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5487) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_00 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LB0LF_0RC1LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0RA1RE_0RB0RF_0LC1RG_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_01 : ~halts (TM_from_str "1RB0RB_0RC0RB_0RD0LE_1RE1LF_0LF---_1LF1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_0LD0RE_1LE1RF_0RF---_1RF1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_02 : ~halts (TM_from_str "1RB0RB_0RC1LB_1RD0LG_0LE1RC_---1LF_0LD0LB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RB_1LD0RG_0RE1LC_---1RF_0RD0RB_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0LG---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LB0LE_0LA1LF_1LG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_0RB0RE_0RA1RF_1RG1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_1LG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RB0RE_0RA1RF_1RG0LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_06 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LA0LB_0LG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1RA0RB_0RG1RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_07 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_1RD---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_1LD---_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_1RF0RB_0RG---_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_09 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RE---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_1RF0RB_0LE---_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_10 : ~halts (TM_from_str "1RB0RB_0RC1RC_1LD1RB_0RE---_1LG1LF_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LC_1RD1LB_0LE---_1RG1RF_0RG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD1RC_1LA1LE_1LG0LF_0RF0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD1LC_1RA1RE_1RG0RF_0LF0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_12 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LF1LD_0LE1LG_1LC0RA_1RD---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RF1RD_0RE1RG_1RC0LA_1LD---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_13 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA1RD_---0LE_0RE1LF_1LG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA1LD_---0RE_0LE1RF_1RG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_14 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LC1RA_1LE---_1LD1LF_0RG0RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RC1LA_1RE---_1RD1RF_0LG0LF_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_15 : ~halts (TM_from_str "1RB0RB_1RC0LC_0LD0RA_0LE1LC_1LF---_1LG0LF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_0RD0LA_0RE1RC_1RF---_1RG0RF_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_16 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RG_---1LE_0RB1LF_1RA0LD_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LG_---1RE_0LB1RF_1LA0RD_1RG0RF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_17 : ~halts (TM_from_str "1RB0RC_0LC0LD_0RA1LB_1LF0LE_1RF1LC_1RG---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RD_0LA1RB_1RF0RE_1LF1RC_1LG---_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_18 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LD1RC_1LE1LB_1LF0LD_1RG0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_1RD1LC_1RE1RB_1RF0RD_1LG0LF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_19 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE0LG_1LC0LE_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LA0RD_0RE0RG_1RC0RE_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_20 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1LC_1RB1LA_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0LD1RC_1LB1RA_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_21 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LA1RD_0RE1LD_---0LF_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RA1LD_0LE1RD_---0RF_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_22 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LA_0RE0LD_1LF0RB_0LE0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RA_0LE0RD_1RF0LB_0RE0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_23 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0RA0LE_0LC1LF_1LG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LA_0LA0RE_0RC1RF_1RG0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5487_24 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RC_1LE0LB_1LF0LG_1RF0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB1LC_1RE0RB_1RF0RG_1LF0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
