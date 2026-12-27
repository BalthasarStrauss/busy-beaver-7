(* CTL7D_3595.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3595) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_0RA1LA_1RC1RG_1RF1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0RD_0LA1RA_1LC1LG_1LF1RC_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_01 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LA1RD_0RC1LE_---0RA_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1RA1LD_0LC1RE_---0LA_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RF0LD_0LE0LC_0LC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LF0RD_0RE0RC_0RC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD1LC_1RA0LE_1LC0LF_1RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD1RC_1LA0RE_1RC0RF_1LG0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_04 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RG_1RA0LE_1RE1LF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LG_1RE0LG_1LA0RE_1LE1RF_1LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_05 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RG_0LE1LD_0LF0LE_1LB0LA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LG_0RE1RD_0RF0RE_1RB0RA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_06 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LA_0RE0RC_0LF0RD_1LG1LC_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RA_0LE0LC_0RF0LD_1RG1RC_0RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_07 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD---_1RE0RG_1LA0RF_1RD0LB_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD---_1LE0LG_1RA0LF_1LD0RB_0LC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_09 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1LA_1LE0RB_---0LA_0LE1LC_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD1RA_1RE0LB_---0RA_0RE1RC_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0RG_1RE0RF_1LB0LD_0LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0LG_1LE0LF_1RB0RD_0RA0RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_11 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_1RG0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_12 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD1RE_0LA1LD_0RG1LF_0LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD1LE_0RA1RD_0LG1RF_0RB0LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RA_1LE0RA_1LA---_1LG0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LA_1RE0LA_1RA---_1RG0LA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_14 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LG0LD_0RE1RD_1RF---_1RC1RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RF_1RG0RD_0LE1LD_1LF---_1LC1LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_15 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RD1LC_---0RE_1RF1LC_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_1LD1RC_---0LE_1LF1RC_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_16 : ~halts (TM_from_str "1RB1LG_0LC0RC_0RF1LD_0LE---_1LF0LE_1RB1LA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_0LF1RD_0RE---_1RF0RE_1LB1RA_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_17 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1LD_0RE1LC_---1RF_1RB1RF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1RD_0LE1RC_---1LF_1LB1LF_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_18 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE0LB_1RF1LA_1RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE0RB_1LF1RA_1LB1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_19 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RA0RD_1LE0LC_1LF1LB_1LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0LA0LD_1RE0RC_1RF1RB_1RA0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_20 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0RA_1LA0LB_---1LF_1LG1LD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0LA_1RA0RB_---1RF_1RG1RD_1LC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_21 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LD_1LE0RB_0RF0LF_1LC1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RD_1RE0LB_0LF0RF_1RC1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_22 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1LF_1LE0LA_0LF0LF_1RB0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1RF_1RE0RA_0RF0RF_1LB0RD_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_23 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD---_1RE0RD_0LB0LE_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD---_1LE0LD_0RB0RE_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3595_24 : ~halts (TM_from_str "1RB1LG_0RC1RD_0RD---_0RE1RB_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_0LD---_0LE1LB_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
