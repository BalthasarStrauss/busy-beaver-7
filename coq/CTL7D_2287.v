(* CTL7D_2287.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2287) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2287_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0LE_1LA0RE_0RF1LA_1RD0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0RE_1RA0LE_0LF1RA_1LD0RB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_---0LE_1LF1LF_1RE1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_---0RE_1RF1RF_1LE1RA_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_02 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LC0LD_1LB0RA_0RC1LF_0LA---_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RC0RD_1RB0LA_0LC1RF_0RA---_1RE1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RF_1LF1RE_1RD---_1LG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LF_1RF1LE_1LD---_1RG1LB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_04 : ~halts (TM_from_str "1RB0LG_1RC1LF_0LD1LG_0RF0RE_1RD---_1LB1RA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0RD1RG_0LF0LE_1LD---_1RB1LA_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_05 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1RF_0LE0LD_1RE0RC_---1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD1LF_0RE0RD_1LE0LC_---1LA_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_06 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---0LE_1LF1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---0RE_1RF1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RG1LE_---0LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LG1RE_---0RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_08 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_09 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD1LC_1LE0RC_---1LF_1RE1LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1LD1RC_1RE0LC_---1RF_1LE1RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_10 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD0RG_1LE1RA_1LF0LF_1RC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB0RC_1LD0LG_1RE1LA_1RF0RF_1LC0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_11 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA1LE_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA1RE_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_12 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1LE0RF_1RD---_1LF1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1RE0LF_1LD---_1RF1RC_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_1LE0LD_1LF0LC_0LG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1LD_1RE0RD_1RF0RC_0RG1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_14 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LE_1RB0LC_1LC0RF_1RG---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD0RE_1LB0RC_1RC0LF_1LG---_1LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_15 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1LC_1LE0LD_0RF1RE_---1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1RC_1RE0RD_0LF1LE_---1LG_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_16 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RD0LD_1LB1RA_1LF1LE_1LG1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0LD0RD_1RB1LA_1RF1RE_1RG1RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_17 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE---_0LC1LG_1LA1RE_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE---_0RC1RG_1RA1LE_0RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_18 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF1RD_---1LE_1LB0LF_1LE0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0LF1LD_---1RE_1RB0RF_1RE0LG_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_19 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LG1RD_0RC1LE_---0LF_1RD0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RG1LD_0LC1RE_---0RF_1LD0RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_20 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LC0LC_0RF0RC_1LE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RC0RC_0LF0LC_1RE1RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_21 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LC_0LE0LC_0RF1RG_1RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RC_0RE0RC_0LF1LG_1LA1LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LE_1LF1LE_1LC0LC_1LA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD0RE_1RF1RE_1RC0RC_1RA1RG_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_23 : ~halts (TM_from_str "1RB0RB_0LC---_0LA1LD_1RE1LD_0LF0RF_1RG1LC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC---_0RA1RD_1LE1RD_0RF0LF_1LG1RC_0LD0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2287_24 : ~halts (TM_from_str "1RB0RB_0LC0LA_0LD1LD_1RE0LA_1RG0RF_1RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RA_0RD1RD_1LE0RA_1LG0LF_1LE0LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
