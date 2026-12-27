(* CTL7D_5597.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5597) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_00 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD---_0LD1RA_1LE0RF_0RA0RG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD---_0RD1LA_1RE0LF_0LA0LG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_01 : ~halts (TM_from_str "1RB0RB_0RC1LB_1RD0LF_1LE1RC_---1RC_0LA1LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RB_1LD0RF_1RE1LC_---1LC_0RA1RG_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_02 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0LA---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0RA---_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LG_0LE1RC_---1LF_1LC1LB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RG_0RE1LC_---1RF_1RC1RB_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_0LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RA0RE_0RA1RF_0RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_1LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RA0RE_0RA1RF_1RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RC0LE_0LA1LF_1LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1LC0RE_0RA1RF_1RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_1LG1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LC_0RA1RC_1RG1RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_08 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LG_1LF1LC_1RD---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RG_1RF1RC_1LD---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_09 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_0RE0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_1RA1RE_0RG0RF_0LE0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_10 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RD0RC_0RE0RG_1LF---_0LF1RC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LD0LC_0LE0LG_1RF---_0RF1LC_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_11 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RD1RA_---1RE_1LF0RE_1LG1LB_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LD1LA_---1LE_1RF0LE_1RG1RB_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LA0LD_0LC0LF_1RA0LC_1LD0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RA0RD_0RC0RF_1LA0RC_1RD0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RG1LD_0LE0LA_1RF0LC_0LB---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LG1RD_0RE0RA_1LF0RC_0RB---_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_14 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0LF_1LB1RA_---1LF_0LG1LC_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0RF_1RB1LA_---1RF_0RG1RC_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_15 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LG_1LE---_0RB1LG_0LA1RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RG_1RE---_0LB1RG_0RA1LA_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_16 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RD1RC_0LE1LF_0LD1LD_1LG1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LD1LC_0RE1RF_0RD1RD_1RG1RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_17 : ~halts (TM_from_str "1RB0RC_0RC1LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_0LD0RB_1RE1LD_1RC1RF_0RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_18 : ~halts (TM_from_str "1RB0RC_1LA---_1RE0LD_1LE0LG_1RA1RF_1RA1LD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE0RD_1RE0RG_1LA1LF_1LA1RD_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_19 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0LD_0RB0LE_0LF0LC_0RG1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA0RD_0LB0RE_0RF0RC_0LG1RG_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_20 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LA0RD_1LB1RD_1LF1LG_0RD---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1RA0LD_1RB1LD_1RF1RG_0LD---_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_21 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD1LC_0RF1RE_---1RF_1RA0LB_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD1RC_0LF1LE_---1LF_1LA0RB_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_22 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD1LC_0LE0RE_---1LA_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD1RC_0RE0LE_---1RA_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_23 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LD_1LA1RF_0RF1LE_---1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1LD1RD_1RA1LF_0LF1RE_---1LG_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5597_24 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD---_1LE0RA_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD---_1RE0LA_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
