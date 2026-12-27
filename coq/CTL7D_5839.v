(* CTL7D_5839.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5839) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_1LF0LA_0RF0LD_1LF0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LE_1RF0RA_0LF0RD_1RF0LG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_1LG0LA_0RF0LG_1LD1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LE_1RG0RA_0LF0RG_1RD1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_02 : ~halts (TM_from_str "1RB1RB_1RC0LG_1LD0RA_1LB0LE_0RE0RF_0LD---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RG_1RD0LA_1RB0RE_0LE0LF_0RD---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_03 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_0LE1RA_1LF0LF_1LG0LE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD---_0RE1LA_1RF0RF_1RG0RE_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_04 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD1RA_1LB---_1RF0LG_1RC1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1LD1LA_1RB---_1LF0RG_1LC1RB_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_05 : ~halts (TM_from_str "1RB1RC_0RC1RD_1RD0RA_1LE0RD_1LF0LB_0LE1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_1LD0LA_1RE0LD_1RF0RB_0RE1RG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_06 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_0RC1LE_0LF1LD_0RD1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_0LC1RE_0RF1RD_0LD1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE0LD_0LB1LG_0LA0RF_0RD---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE0RD_0RB1RG_0RA0LF_0LD---_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_---1RA_1RE1LG_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_---1LA_1LE1RG_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_---0LE_1LF1LC_1RG0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_---0RE_1RF1RC_1LG0RD_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_10 : ~halts (TM_from_str "1RB1RD_0RC---_1LC1RA_0RA0RE_1LE0LF_0LG0LF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RC1LA_0LA0LE_1RE0RF_0RG0RF_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_11 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0RE_1LE0RF_1RE0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0LE_1RE0LF_1LE0LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_12 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_0LG1LF_1RA1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_0RG1RF_1LA1RB_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_13 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_---1RE_1LG0RF_1RC0RE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_---1LE_1RG0LF_1LC0LE_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_14 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_1LE0RB_1LF0RD_1LG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_1RE0LB_1RF0LD_1RG0LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE---_1RF0RB_1LG0RE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE---_1LF0LB_1RG0LE_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_16 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE0RD_0LG0RB_1LF---_0RG1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RE0LD_0RG0LB_1RF---_0LG1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_17 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE1LF_1RA1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE1RF_1LA1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_18 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LG0LD_1LE1RA_1LF0RB_0RA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RG0RD_1RE1LA_1RF0LB_0LA0RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LA0RA_1LE1RA_0RC0LF_0LE0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RA0LA_1RE1LA_0LC0RF_0RE0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_20 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RB1LD_1RA0LE_1LB1LF_1LF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LB1RD_1LA0RE_1RB1RF_1RF1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_21 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1LE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1RE_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_22 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RB_0LG1LE_---0LF_1LG1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_1RD0LB_0RG1RE_---0RF_1RG1RF_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_23 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RB_1RB1LE_---0LF_1LG1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_1RD0LB_1LB1RE_---0RF_1RG1RF_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5839_24 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LA1LD_0LE1LG_1RA0LF_0RA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RA1RD_0RE1RG_1LA0RF_0LA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
