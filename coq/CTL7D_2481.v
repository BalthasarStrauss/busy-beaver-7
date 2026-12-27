(* CTL7D_2481.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2481) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LG1LD_1RB0LD_1RF0LA_1RA0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_0RG1RD_1LB0RD_1LF0RA_1LA0LF_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_01 : ~halts (TM_from_str "1RB1LG_0LC1RD_0RF1LA_0RE0RC_1RC0RG_0LA---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_0LF1RA_0LE0LC_1LC0LG_0RA---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_02 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LF_1LE0RE_1LF1LE_1RA---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RF_1RE0LE_1RF1RE_1LA---_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_03 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0RE_1LA0LA_---1RF_1RD1RB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0LE_1RA0RA_---1LF_1LD1LB_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_04 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0RC_0LE1LG_1RF---_1LA0LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0LC_0RE1RG_1LF---_1RA0RF_1RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_05 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RE_1LE---_1LF1RB_1LA0LG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LE_1RE---_1RF1LB_1RA0RG_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_06 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD1LC_1RE1RA_---0RF_0RB0RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD1RC_1LE1LA_---0LF_0LB0LD_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_07 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD1LB_0LA0RE_1LD0RF_1LC0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1LD1RB_0RA0LE_1RD0LF_1RC0LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1LD_1RE0LA_1LF0RB_1RA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1RD_1LE0RA_1RF0LB_1LA0RB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_09 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_10 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RA1LD_0LE0LC_0LF0LA_1RF0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1LA1RD_0RE0RC_0RF0RA_1LF0LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_11 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LF_1RE0LG_1RF0RG_1LA1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RF_1LE0RG_1LF0LG_1RA1LA_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_12 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RC_1RE0LA_0LF1LC_0LB1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LC_1LE0RA_0RF1RC_0RB1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_13 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RF_0LE1LD_1RF0LD_0RA1RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LF_0RE1RD_1LF0RD_0LA1LG_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_14 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD0RF_1LE1LD_0LA1LE_0RB1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD0LF_1RE1RD_0RA1RE_0LB1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_15 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LE_0RF0LC_0LB1LE_1LF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RE_0LF0RC_0RB1RE_1RF0LA_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_16 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_0LF0LE_0RD1LE_1LA---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_0RF0RE_0LD1RE_1RA---_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_17 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD1RA_1LE0RE_1RF---_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD1LA_1RE0LE_1LF---_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_18 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0LA_0RE0RF_0LF---_1LA0RB_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0RA_0LE0LF_0RF---_1RA0LB_1RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_19 : ~halts (TM_from_str "1RB1RA_0RC0LD_1RD1RG_1RE0LD_0LF0LF_1LB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1LD1LG_1LE0RD_0RF0RF_1RB1RF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_20 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LC0RD_1LF1LE_1LD0LD_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RC0LD_1RF1RE_1RD0RD_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_21 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD---_0RE0RA_1LF0LF_0LB0LG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD---_0LE0LA_1RF0RF_0RB0RG_1LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_22 : ~halts (TM_from_str "1RB1RA_0RC1LF_1LD0RE_1LE1LD_0LA1LE_---0LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1RD0LE_1RE1RD_0RA1RE_---0RG_0RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_23 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2481_24 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD---_1RE1LD_0RG1LF_0LD0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RD---_1LE1RD_0LG1RF_0RD0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
