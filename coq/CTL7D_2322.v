(* CTL7D_2322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RA_0LA0LE_1LC0LE_---0LG_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LA_0RA0RE_1RC0RE_---0RG_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1RE0RD_1LF0LE_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1LE0LD_1RF0RE_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RD_0RE0RG_1LF0LD_1LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LD_0LE0LG_1RF0RD_1RA0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RE_1LE0RG_1LF0LA_0LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LE_1RE0LG_1RF0RA_0RC1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LE0LB_1RF1LE_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RE0RB_1LF1RE_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_05 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RG_1LA1LD_0RA1RB_0LD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LG_1RA1RD_0LA1LB_0RD0RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_06 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RB_1LE0LC_0LA0RF_1RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LB_1RE0RC_0RA0LF_1LA1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_1RE---_1LA1RE_1LE1LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LB_1LE---_1RA1LE_1RE1RF_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LA_0RE0LE_1LF1RB_0LA1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RA_0LE0RE_1RF1LB_0RA1RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_09 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0RD_1RE0LA_1LB0RG_0LD1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD0LD_1LE0RA_1RB0LG_0RD1RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0LA_---0RE_1RF1RF_0LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0RA_---0LE_1LF1LF_0RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LF1LD_0LE1LE_1LA1LC_---0LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RF1RD_0RE1RE_1RA1RC_---0RG_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_12 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD0LB_1RE0RF_1RA0RF_0RC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD0RB_1LE0LF_1LA0LF_0LC1LF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_13 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LA1LA_0LE1LD_0RC0RF_1RE0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0RA1RA_0RE1RD_0LC0LF_1LE0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_1LD1LE_0LA0LE_0LE0RA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_1RD1RE_0RA0RE_0RE0LA_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_15 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_0RE1LA_1LF1RD_1LC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_0LE1RA_1RF1LD_1RC---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_16 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD0LC_1RE0RF_1LF0LA_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0LD0RC_1LE0LF_1RF0RA_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_17 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD---_0RE0RA_1LF1RD_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_0RD---_0LE0LA_1RF1LD_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_18 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1LA_0RE0LF_1LB0RF_0LC1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1RA_0LE0RF_1RB0LF_0RC1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RF0RD_---0RE_1LB1RC_1LG1LF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LF0LD_---0LE_1RB1LC_1RG1RF_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RF1LD_1RE---_1LB1LF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LF1RD_1LE---_1RB1RF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1RD_1LG1LB_0RF1LA_1LD1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1LD_1RG1RB_0LF1RA_1RD1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1RB1LC_1LA1RD_1RD0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1LB1RC_1RA1LD_1LD0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB1LD_1RB0LA_1LF0RC_1LF1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB1RD_1LB0RA_1RF0LC_1RF1LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2322_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_0LE---_1RF0RB_1LA0RC_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_0RE---_1LF0LB_1RA0LC_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
