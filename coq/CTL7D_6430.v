(* CTL7D_6430.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6430) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD1RB_0LD1LE_0LB0LG_1RB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD1LB_0RD1RE_0RB0RG_1LB0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_01 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LD0RD_1LE1RA_---1LA_1RD1LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0RD0LD_1RE1LA_---1RA_1LD1RG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA0RB_1RB0LD_1LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RA0LB_1LB0RD_1RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RB0LD_1RA1LC_---1RG_0RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE0LD_0LC0LF_0RA0RD_1LC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE0RD_0RC0RF_0LA0LD_1RC0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LC0LD_1RB1LE_0LF1LD_1RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RC0RD_1LB1RE_0RF1RD_1LG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LA1LD_0LE0LG_0RA1LB_0RD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RA1RD_0RE0RG_0LA1RB_0LD1LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_0LB1LD_1RE1RF_1RA1RE_---1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_0RB1RD_1LE1LF_1LA1LE_---1LG_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_08 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1LG_0RE0RD_1RF0LF_1LF0RC_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_0LD1RG_0LE0LD_1LF0RF_1RF0LC_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_0LE0LC_0RB1LG_1RF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RF1RD_0RE0RC_0LB1RG_1LF0LA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_11 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RG_---0LE_0RB1LF_1RA0LD_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LG_---0RE_0LB1RF_1LA0RD_1RG0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_12 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_0LC1LE_0RC1LF_0RF0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RD1LA_0RC1RE_0LC1RF_0LF0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RA1LG_0LB---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LA1RG_0RB---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA---_0RG1LE_0LE1RA_1LF1LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA---_0LG1RE_0RE1LA_1RF1RE_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_15 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LF1LD_0LE1LC_1LB0RA_1LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0RF1RD_0RE1RC_1RB0LA_1RG1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_16 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LF1LD_0LE1LC_1RC0RA_1LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0RF1RD_0RE1RC_1LC0LA_1RG1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_17 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RD0LD_1LE0RA_1LC0LA_1RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_0LD0RD_1RE0LA_1RC0RA_1LG1LE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB0LD_0RC0LC_1RA---_0LG1LF_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LB0RD_0LC0RC_1LA---_0RG1RF_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_19 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB0LD_1LE0LC_1LF0RD_1RA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0LB0RD_1RE0RC_1RF0LD_1LA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_20 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF0LD_0RE1LG_1RC---_0RB1LE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1RF0RD_0LE1RG_1LC---_0LB1RE_1LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_21 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD0RD_1LE1RD_0RA1LF_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RB_1RD0LD_1RE1LD_0LA1RF_1RC0RE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_22 : ~halts (TM_from_str "1RB0RG_0RC1RD_0RD1RA_1LE0RD_1LF1LB_0LE1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0LD1LA_1RE0LD_1RF1RB_0RE1RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_23 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LC0LD_---1LE_1LF0LE_0RA0LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RC0RD_---1RE_1RF0RE_0LA0RD_0RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6430_24 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_0LD1RA_1LE0RF_0RB0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD---_0RD1LA_1RE0LF_0LB0LG_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
