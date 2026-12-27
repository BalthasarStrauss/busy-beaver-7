(* CTL7D_3389.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3389) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LA_1LA1LE_1LF1LG_0LC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1RA_1RA1RE_1RF1RG_0RC0RC_0LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LA_1LA1LG_1LF---_0LC0LC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1RA_1RA1RG_1RF---_0RC0RC_1RF1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_1LA0LB_1LF---_0LA0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LG_1RA0RB_1RF---_0RA0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0LE1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0RE1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_0LA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_0RA0RG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LC_1LE0LA_1LF0LG_1LA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD1RC_1RE0RA_1RF0RG_1RA1RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LF_1LE0RB_1LF1LD_0RF0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0RF_1RE0LB_1RF1RD_0LF0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA---_1RE0RG_1RF0LA_0LG1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA---_1LE0LG_1LF0RA_0RG1RF_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1LG_1LD1LC_1RB0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD0RA_1RA1RG_1RD1RC_1LB0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LC_1LA0LG_1LA0LA_1RB0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RC_1RA0RG_1RA0RA_1LB0RF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LG_1LA0LD_1LD0LC_0RA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RG_1RA0RD_1RD0RC_0LA0LB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LC_1LE1RA_1RG1LF_1RC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RC_1RE1LA_1LG1RF_1LC0LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LG_1LA0LD_1LD0LC_0RA0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RG_1RA0RD_1RD0RC_0LA0LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LB1RD_1LE0RB_0LF1LD_0LA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RB1LD_1RE0LB_0RF1RD_0RA0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_14 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_1LD1LE_1LB---_0RG0RF_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD1LF_1RD1RE_1RB---_0LG0LF_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_15 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LD1RF_1LA1LG_1LD0LA_0RB0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_0RD1LF_1RA1RG_1RD0RA_0LB0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_16 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA1RF_1RG0LA_1RA1RC_1RB1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA1LF_1LG0RA_1LA1LC_1LB1LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_17 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1RE0RD_0LB0LA_1LE1LG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1LE0LD_0RB0RA_1RE1RG_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_18 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RG_0RE1RB_0LF0LB_1LA1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0LG_0LE1LB_0RF0RB_1RA1RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RA_1LE---_1LG1LA_1LE1RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0LA_1RE---_1RG1RA_1RE1LB_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_20 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0LD1RE_1LA0LA_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_0RD1LE_1RA0RA_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_21 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RA_1LA1RA_0LE0LF_1RA1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LA_1RA1LA_0RE0RF_1LA1RC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_22 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG1LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG1RC_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3389_23 : ~halts (TM_from_str "1RB0LE_1LC0LC_0LD1LB_1RE0LF_1RA0RD_0LE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_0RD1RB_1LE0RF_1LA0LD_0RE1RG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3389_24 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RD0LB_0LF0RE_1RF---_0RC0RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LD0RB_0RF0LE_1LF---_0LC0LA_1RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
