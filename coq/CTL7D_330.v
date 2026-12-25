(* CTL7D_330.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 330) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RC_0LE1RB_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LC_0RE1LB_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD0RF_0LA0LG_1LC1LE_0RD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD0LF_0RA0RG_1RC1RE_0LD0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0LA_1LE0RB_1RF0LD_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0RA_1RE0LB_1LF0RD_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_0LD0RB_1LA---_1LF0RE_1LG1RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_0RD0LB_1RA---_1RF0LE_1RG1LA_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_0LD0RF_1LA---_0LB1LE_1LE0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_0RD0LF_1RA---_0RB1RE_1RE0LG_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0LE_0LA1LE_1RF1LG_1RB1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0RE_0RA1RE_1LF1RG_1LB1RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1LC_0LA1LG_1LA1LC_0RA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1RC_0RA1RG_1RA1RC_0LA1LF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_0RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_0LC0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_0RC1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_0LC1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_1RF1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_1LF1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_1RF1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_1LF1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_330_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_1LA0RB_0RC0LA_0RA1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LG_1RA0LB_0LC0RA_0LA1RE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_12 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_1LE0RC_1LB1LE_1LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_1RE0LC_1RB1RE_1RE1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_13 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LF_1LE0RG_1LB1LD_0LA---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RF_1RE0LG_1RB1RD_0RA---_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0LA_1LC0RE_1RF1RD_1RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0RA_1RC0LE_1LF1LD_1LG1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_15 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0LF_0LA1RD_0LB1LE_1RF0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0RF_0RA1LD_0RB1RE_1LF0LD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_16 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RA_1LA---_0LF0LE_0RA0LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LA_1RA---_0RF0RE_0LA0RD_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_17 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RE_1LA---_0LF0LA_0RA0LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LE_1RA---_0RF0RA_0LA0RD_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_18 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RE_1LA---_0LF0LE_0RA0LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LE_1RA---_0RF0RE_0LA0RD_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_19 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_0LA0LF_1RC0RC_0RC0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LE_0RA0RF_1LC0LC_0LC0RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_20 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD---_1LE0RB_1LF1LD_1RB1LA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD---_1RE0LB_1RF1RD_1LB1RA_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_21 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RA_1LE1RG_---1LF_0LB1RA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LA_1RE1LG_---1RF_0RB1LA_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_22 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0LG_1LE1RG_1LA1RF_0LF1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0RG_1RE1LG_1RA1LF_0RF1RC_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RG_1LE1LF_1LA0LF_0LD0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LG_1RE1RF_1RA0RF_0RD0RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_330_24 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LA_1LA1LE_1LF1RG_0LC0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1RA_1RA1RE_1RF1LG_0RC0RC_---0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
