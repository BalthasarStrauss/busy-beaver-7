(* CTL7D_1516.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1516) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RC_0LE0LA_1LD1LB_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LC_0RE0RA_1RD1RB_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_01 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_1LA1LC_1LB---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_1RA1RC_1RB---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LF_1LE1LD_0RA0LC_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RF_1RE1RD_0LA0RC_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LE_1RE1RD_1LF0RA_1RE0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0RE_1LE1LD_1RF0LA_1LE0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_05 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LF1LD_0LE1LE_1LA1LC_---1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RF1RD_0RE1RE_1RA1RC_---1LE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_06 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RF0RD_0LE1RF_1RC---_1LG0RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LF0LD_0RE1LF_1LC---_1RG0LE_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_07 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RB1RD_1RE---_1RF0LC_1LA0RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LB1LD_1LE---_1LF0RC_1RA0LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_08 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1LA_1RE1LA_1LF1LB_1LA1LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1RA_1LE1RA_1RF1RB_1RA1RF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LD1LB_1LA---_0RF1LA_0RA1LA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RD1RB_1RA---_0LF1RA_0LA1RA_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_10 : ~halts (TM_from_str "1RB0LG_0LC1LA_---1RD_1LE0RF_0RF0LE_1LG1RF_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_---1LD_1RE0LF_0LF0RE_1RG1LF_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_11 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RF1LD_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LF1RD_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_12 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD1LC_1LB0RC_1LF0LA_---1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LD1RC_1RB0LC_1RF0RA_---1LG_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_13 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RE0RD_1LA1LA_1LF0RG_1LD---_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0LE0LD_1RA1RA_1RF0LG_1RD---_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE0RD_1RC1LE_0RF1LA_---1RD_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RE0LD_1LC1RE_0LF1RA_---1LD_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_15 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_0LE1LG_0RB0LE_1RA0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_0RE1RG_0LB0RE_1LA0RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_16 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0LE1LF_1LC1LB_0LA0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0RE1RF_1RC1RB_0RA0LA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_17 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RC_1LE1RF_0LA1LF_1LE0RD_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LC_1RE1LF_0RA1RF_1RE0LD_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_18 : ~halts (TM_from_str "1RB0LG_0RC0LB_0RD---_1RE1LG_1RF0RA_1LD1RD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_0LD---_1LE1RG_1LF0LA_1RD1LD_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_19 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD1RE_1LB1LD_---0RF_1RA1RF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD1LE_1RB1RD_---0LF_1LA1LF_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_20 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LB0LD_1LE---_1LA1LE_1RA1LA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RB0RD_1RE---_1RA1RE_1LA1RA_0RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_21 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1LC_0LE1RA_1LC1LF_1LE1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD1RC_0RE1LA_1RC1RF_1RE1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_22 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RB_1LE---_1LF0LF_1RF1LC_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LB_1RE---_1RF0RF_1LF1RC_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_23 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LC0RB_0LE0LA_0RA0LF_0LD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RC0LB_0RE0RA_0LA0RF_0RD1RF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1516_24 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD---_0RB1LF_1RD0RF_1LG1RE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD---_0LB1RF_1LD0LF_1RG1LE_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
