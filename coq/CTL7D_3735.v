(* CTL7D_3735.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3735) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_00 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LD0LC_1LE1RF_1RE0RD_1RA1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_0RD0RC_1RE1LF_1LE0LD_1LA1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_01 : ~halts (TM_from_str "1RB0LD_1RC---_0LD0LF_0RG1RE_1LF0RA_0LC1LC_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RD0RF_0LG1LE_1RF0LA_0RC1RC_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_02 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RE_1RA0LA_0RF1RG_0LD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LE_1LA0RA_0LF1LG_0RD1LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_03 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_1LF1LE_1RF1LA_---0RG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_1RF1RE_1LF1RA_---0LG_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_04 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_1LF1LE_1RF1LA_---1RG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_1RF1RE_1LF1RA_---1LG_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_05 : ~halts (TM_from_str "1RB0LD_1RC0LB_1RD---_0LE0RF_0LA1LA_1LD0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1LD---_0RE0LF_0RA1RA_1RD0LG_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RA_1RE1LA_1LC0RG_0LA1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LA_1LE1RA_1RC0LG_0RA1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_1LA0LE_1RE1LD_1RG---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LF_1RA0RE_1LE1RD_1LG---_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF1RG_1RG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF1LG_1LG1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_1RG1LD_---0LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_1LG1RD_---0RG_0RF1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RE_1LE0RE_1LA0LF_1LG1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LE_1RE0LE_1RA0RF_1RG1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0LF_0RA0LE_1RB0LB_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD0RF_0LA0RE_1LB0RB_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_0LF0LE_1RA1LD_0RA1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LC_0RF0RE_1LA1RD_0LA1RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1LE1RB_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1RE1LB_1LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RB_1LA0LA_1RF0RE_1RF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LB_1RA0RA_1LF0LE_1LF0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_15 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0LB_1RG1LE_---0LA_1RD1LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD0RB_1LG1RE_---0RA_1LD1RF_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_16 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_1LA0LE_1RD0LC_1RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_1RA0RE_1LD0RC_1LE1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_17 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RA0LA_1RF1RA_0LE1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LA0RA_1LF1LA_0RE1LC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_18 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RA_1RE0LA_1RF---_1RC0RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1RB0LA_1LE0RA_1LF---_1LC0LG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_19 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RF_1LA0RC_1LG1LC_1RB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LF_1RA0LC_1RG1RC_1LB0RE_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_20 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LC0RA_1LE1LG_1RC0LB_---0LA_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RC0LA_1RE1RG_1LC0RB_---0RA_0RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_21 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RC_0LG1LE_1LB0LF_1RB---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0LC_0RG1RE_1RB0RF_1LB---_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF0RG_0LD0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF0LG_0RD0LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_23 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1LB0LB_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1RB0RB_1LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3735_24 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1LB1RC_1RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1RB1LC_1LE0LG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
