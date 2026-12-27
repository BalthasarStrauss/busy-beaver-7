(* CTL7D_2673.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2673) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RB_1LA0LA_1RC0LF_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LB_1RA0RA_1LC0RF_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RF_1RF0LD_0LB1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LE_0RA0LF_1LF0RD_0RB1LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA1RE_1LE1LF_0LG0LD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA1LE_1RE1RF_0RG0RD_0LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RG_0LB0LG_0RG0LF_1RD---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LG_0RB0RG_0LG0RF_1LD---_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_05 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_06 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RB_1LE0RA_1LG0LF_1RG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0LB_1RE0LA_1RG0RF_1LG---_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_07 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RA_1LE0LD_1LG0LF_1RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1LA_1RE0RD_1RG0RF_1LA0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RD_1LE0RB_0LF1LD_0LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0LD_1RE0LB_0RF1RD_0RA1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LE0RG_0LA0LF_1LA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LB_1RE0LG_0RA0RF_1RA0RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RG_1LA0RC_1LF0RD_0LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LG_1RA0LC_1RF0LD_0RA0RF_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0LD1RE_1LA0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_0RD1LE_1RA0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_12 : ~halts (TM_from_str "1RB0LE_1LB1RC_0LF0RD_1LE1RG_1LA0LA_---0RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0RF0LD_1RE1LG_1RA0RA_---0LA_0LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_13 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RG0LD_0RE---_1RF0LF_0RB1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LG0RD_0LE---_1LF0RF_0LB1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_14 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RA0LD_0LB0LB_1RC1RF_0RE---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LA0RD_0RB0RB_1LC1LF_0LE---_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_15 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD0LB_1RE1LG_1RF---_0RB0RE_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RD0RB_1LE1RG_1LF---_0LB0LE_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA1RF_1LA0LA_1RG---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA1LF_1RA0RA_1LG---_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_18 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA---_0LF1RB_1RC0LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA---_0RF1LB_1LC0RG_0RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_19 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0RA0LA_0LF0RA_0RF1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_---1RD_0LA0RA_0RF0LA_0LF1RG_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_21 : ~halts (TM_from_str "1RB0LE_1LC1RF_---0LD_1RE0RG_1LA0LB_0LG1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_---0RD_1LE0LG_1RA0RB_0RG1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_22 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG0LD_1RE0RA_1LA1RC_1LE1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG0RD_1LE0LA_1RA1LC_1RE1LE_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_23 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1RD0RE_0RF---_0RG0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_1LD0LE_0LF---_0LG0LA_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2673_24 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_0RC1LE_1RG0LF_1RG1LC_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_0LC1RE_1LG0RF_1LG1RC_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
