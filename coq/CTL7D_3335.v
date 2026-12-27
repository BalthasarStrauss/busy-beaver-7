(* CTL7D_3335.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3335) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RB_0RD0LE_1LF1LD_1RC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LB_0LD0RE_1RF1RD_1LC0RF_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_01 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RC_0RG0LE_1LF0LA_0LC0RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RD1LC_0LG0RE_1RF0RA_0RC0LC_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_02 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD1LC_0RE1LB_---1RF_0RA1RF_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD1RC_0LE1RB_---1LF_0LA1LF_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_03 : ~halts (TM_from_str "1RB1RD_0LC0RG_---1RD_1LE0RA_1LF0LE_1LA0LB_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_---1LD_1RE0LA_1RF0RE_1RA0RB_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_04 : ~halts (TM_from_str "1RB1RD_0LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD0LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_05 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA0LE_1LC0RA_0LF1LG_0LB1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA0RE_1RC0LA_0RF1RG_0RB1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3335_06 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD---_0RE1RG_1RA0LF_1LE1LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD---_0LE1LG_1LA0RF_1RE1RF_0RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_07 : ~halts (TM_from_str "1RB1RD_0RC1RF_0RD---_1LD0LE_1RA0LG_1RG1LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_0LD---_1RD0RE_1LA0RG_1LG1RA_1LB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_08 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1LE_0LE0LC_1RA1LD_0RG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD1RE_0RE0RC_1LA1RD_0LG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_09 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1RG_0LE0LD_0RA0LC_1RF0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD1LG_0RE0RD_0LA0RC_1LF0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD0LB_1LE---_1RA1RF_1RF0RE_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD0RB_1RE---_1LA1LF_1LF0LE_1RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LD_1RE0LB_1RF---_0LG1RC_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RD_1LE0RB_1LF---_0RG1LC_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1RA_1LE0RC_1RF0LF_0RB0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1LA_1RE0LC_1LF0RF_0LB0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_13 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RA1LA_1LD0LE_1LF1LG_0LC---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0LA1RA_1RD0RE_1RF1RG_0RC---_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_14 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RF1RA_0RE---_0RC0LG_1LE0RG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LF1LA_0LE---_0LC0RG_1RE0LG_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LF1LD_0LE0RA_1RA1LB_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RF1RD_0RE0LA_1LA1RB_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_16 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LA1RC_1LE1LF_1RB1LD_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RA1LC_1RE1RF_1LB1RD_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_17 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_0RB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_0LB0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_18 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_0RF1RA_---1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_0LF1LA_---1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_19 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_0RF1RA_---1LG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_0LF1LA_---1RG_1LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_20 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0LE_0RF1RE_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0RE_0LF1LE_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_21 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RD0LC_1RE---_1RF1RE_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LD0RC_1LE---_1LF1LE_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_22 : ~halts (TM_from_str "1RB1RD_1LC1RD_1RE0LD_1LE0RE_1RF0LC_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_1LE0RD_1RE0LE_1LF0RC_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_23 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LD_0LC0LF_0RG0RD_1RD1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RD_0RC0RF_0LG0LD_1LD1RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3335_24 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LD_0LC0LG_0RD0RF_0RC---_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RD_0RC0RG_0LD0LF_0LC---_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
