(* CTL7D_473.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RG_1LE---_0LA0LF_0LD0LB_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LG_1RE---_0RA0RF_0RD0RB_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD1RC_0LE0RF_0RB0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD1LC_0RE0LF_0LB0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD1RG_1RE0LB_0RC1LF_---0LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD1LG_1LE0RB_0LC1RF_---0RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_03 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD---_1LB0RA_1RF1LE_1RG1LA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD---_1RB0LA_1LF1RE_1LG1RA_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RF_1RE---_0LF1RA_0LG1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0LF_1LE---_0RF1LA_0RG1RF_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_05 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1RA_1LB0LF_1LF0LA_0LB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1LA_1RB0RF_1RF0RA_0RB0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD1LA_1RE1RD_1LF0RC_---1LC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD1RA_1LE1LD_1RF0LC_---1RC_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RA_1LE0RG_0LA0LD_---1RB_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1LA_1RE0LG_0RA0RD_---1LB_0RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD---_0RE1LE_1LF1RB_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD---_0LE1RE_1RF1LB_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_0LE1LD_1LA1RF_1RC---_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_0RE1RD_1RA1LF_1LC---_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_1LE0LG_---1LF_1RD0LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_1RE0RG_---1RF_1LD0RD_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RG_1LE1LD_1RC1LF_0LD---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LG_1RE1RD_1LC1RF_0RD---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE0RB_1RB0LF_1LG---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1RG_1RE0LB_1LB0RF_1RG---_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RE_1LE0LA_0RB0LF_1RF1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LE_1RE0RA_0LB0RF_1LF1RD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_14 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RF_1LE0LE_0LA1LD_1LD0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LF_1RE0RE_0RA1RD_1RD0LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_15 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RF_1LE0LE_0LA1LD_1LD0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LF_1RE0RE_0RA1RD_1RD0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_16 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RG_1LE1LD_0LF0LC_0RA---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LG_1RE1RD_0RF0RC_0LA---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_17 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LF_1RE1RA_1LF---_0LG1LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RF_1LE1LA_1RF---_0RG1RA_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_18 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0RC_1LE0LB_0LF0LF_1LA---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0LC_1RE0RB_0RF0RF_1RA---_0RD0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_19 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0RE_1LE1RB_0LF---_0RG0LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0LE_1RE1LB_0RF---_0LG0RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD---_1RE0RD_1LF1RD_0LB0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD---_1LE0LD_1RF1LD_0RB0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_21 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RA_1LE0LE_1LF0LD_0LA1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LA_1RE0RE_1RF0RD_0RA1RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_22 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RC_1RD1LE_---0LF_1LA1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LC_1LD1RE_---0RF_1RA1RF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RC_1RE0LF_---1LD_1LA1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LC_1LE0RF_---1RD_1RA1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_473_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RD_1LE0LD_0LG1RF_1LD1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LD_1RE0RD_0RG1LF_1RD1LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
