(* CTL7D_4809.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4809) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1LE1LE_1LA0LD_1LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1RE1RE_1RA0RD_1RB1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RB1LA_1RD0LA_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1LB1RA_1LD0RA_0LG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_---1LA_1LA0LA_1RB1RG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_---1RA_1RA0RA_1LB1LG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LD_1LE0RE_1RA1LF_0LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RD_1RE0LE_1LA1RF_0RA0LG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_0LE1LD_1RF1LE_0RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LA_0RE1RD_1LF1RE_0LA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RD_---1LA_1RF0LA_0LD0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LD_---1RA_1LF0RA_0RD0RD_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_06 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD1RG_1LE1LD_1RF0LB_---0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RD1LG_1RE1RD_1LF0RB_---0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_1LA1LD_1LF0LC_---0LG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LA_1RA1RD_1RF0RC_---0RG_0LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LE1LD_1RF0LD_0RA1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD---_1RE1RD_1LF0RD_0LA1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD---_1LE0RE_1LA0LB_0RG1RA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD---_1RE0LE_1RA0RB_0LG1LA_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RG_0LE1LD_1RF0LB_0RA---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD0LG_0RE1RD_1LF0RB_0LA---_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_11 : ~halts (TM_from_str "1RB0LF_0LC0LC_1LD1RD_1RE0LA_1LA0RD_1LG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RC_1RD1LD_1LE0RA_1RA0LD_1RG1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_0LG1RA_1RG0LE_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_0RG1LA_1LG0RE_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_1LE1LC_1LB1LG_1RA1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_1RE1RC_1RB1RG_1LA1RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_14 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_1LE1LC_1LB1LG_1RA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_1RE1RC_1RB1RG_1LA1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_15 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LB1LD_1RE1LA_0LG1RA_1LA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RB1RD_1LE1RA_0RG1LA_1RA0RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_16 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_1RE---_1LF1RG_1LA0LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_1LE---_1RF1LG_1RA0RA_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_17 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RB1LD_1RE1LA_1LG1RC_1LA1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LB1RD_1LE1RA_1RG1LC_1RA1RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_18 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LA1LD_0RE0LG_---0RF_1LB0RF_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RA1RD_0LE0RG_---0LF_1RB0LF_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_19 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RB0LD_0RE0LG_1LF1RE_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_0LB0RD_0LE0RG_1RF1LE_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_20 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0LA_0LE1RG_1LB1LE_1RD1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0RA_0RE1LG_1RB1RE_1LD1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_1LE0LG_0RA1LC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LA_1RE0RG_0LA1RC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_22 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD---_1RE1LF_1RF0RG_1LD0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD---_1LE1RF_1LF0LG_1RD0LA_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_23 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RB_1LE---_0LA0LD_1LG0RA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LB_1RE---_0RA0RD_1RG0LA_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4809_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RB_1RE---_1LA1RE_1LE1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LB_1LE---_1RA1LE_1RE1RF_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
