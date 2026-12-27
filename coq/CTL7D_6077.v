(* CTL7D_6077.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6077) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD---_1LE1LA_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD---_1RE1RA_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RE_0LF0LG_1LC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LE_0RF0RG_1RC0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD0RB_1LA1RE_1RB0LF_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD0LB_1RA1LE_1LB0RF_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1RC_1LA1RF_0LB0LA_0RG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1LC_1RA1LF_0RB0RA_0LG0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0LG_1LE---_0LF1LC_0RB1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0RG_1RE---_0RF1RC_0LB1LA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RD_0LA0RD_1LF1LC_1LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD1LD_0RA0LD_1RF1RC_1RG0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_06 : ~halts (TM_from_str "1RB1LE_1LC---_0RE0RD_1RA1RC_1LF1RD_0LG0LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LE0LD_1LA1LC_1RF1LD_0RG0RD_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_0LG1LA_1LF0LD_1LA1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1RD1LC_0RG1RA_1RF0RD_1RA1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_---0LD_1LE1LA_1RE1LB_1LB1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_---0RD_1RE1RA_1LE1RB_1RB1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_09 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RE_1LB0RF_0RC0LB_0LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LE_1RB0LF_0LC0RB_0RB0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_10 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0RA_0LE---_0LF0LF_0RG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD0LA_0RE---_0RF0RF_0LG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RD_0RE1RD_1LF1LA_1RE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LD_0LE1LD_1RF1RA_1LE0LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_0LD0RF_1RG1LA_0RB0RF_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_0RD0LF_1LG1RA_0LB0LF_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_---0LA_1LF0LD_1LB1RG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_---0RA_1RF0RD_1RB1LG_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_14 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RB_1LA1RD_---0LF_1LG1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD0LB_1RA1LD_---0RF_1RG1RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_15 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0LB_0LE1RC_---1LA_0LG1LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0RB_0RE1LC_---1RA_0RG1RC_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_16 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LB0LD_0LE1LE_0RF1LC_1RF0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1RB0RD_0RE1RE_0LF1RC_1LF0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_17 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA---_1LE1RE_0LB1RA_0RG0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA---_1RE1LE_0RB1LA_0LG0RF_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_18 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD1LE_1LE---_0LE1RA_1LA1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD1RE_1RE---_0RE1LA_1RA1RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_19 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE1LD_1RE1LD_1LA0RD_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE1RD_1LE1RD_1RA0LD_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_20 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RF0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0LF0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_21 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE0LD_0RD1RA_0LC0LF_---1LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RE0RD_0LD1LA_0RC0RF_---1RG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_22 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0RB_1LE1RC_0LG0LA_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1LD0LB_1RE1LC_0RG0RA_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_23 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD1RC_1LA1LE_0RB0LD_0LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RD1LC_1RA1RE_0LB0RD_0RG0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6077_24 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LF1LD_0RE0LB_0RF1RE_1LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RF1RD_0LE0RB_0LF1LE_1RG0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
