(* CTL7D_3021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3021) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_00 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RG_1LE0RD_0LB1LA_0LE1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LG_1RE0LD_0RB1RA_0RE1RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3021_01 : ~halts (TM_from_str "1RB1RA_1LB1RC_1LE0LD_1LG1LC_1LF0RA_1LA---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1LC_1RE0RD_1RG1RC_1RF0LA_1RA---_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_02 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LE0RD_0RB1RC_1RA1LF_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1RE0LD_0LB1LC_1LA1RF_1RG---_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_03 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_0RG0RF_0RC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_0LG0LF_0LC0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1RD1LE_0LC1LF_0LG1RB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1LD1RE_0RC1RF_0RG1LB_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LG_1LB0LF_---0LB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RG_1RB0RF_---0RB_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3021_06 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE1LD_0RE1RF_1RA0LC_1RG1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RE1RD_0LE1LF_1LA0RC_1LG1RG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1RA1LF_0RC1RF_1RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1LA1RF_0LC1LF_1LA1LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1RA1LD_0RC0RB_0LG---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RF0RD_1LA1RD_0LC0LB_0RG---_1RB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_0LE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_0RE0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1LA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1RA0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1LA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1RA0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1LE1LG_1LF1LE_1RA0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_1RE1RG_1RF1RE_1LA0RE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_13 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA1LD_1LC1LE_0LD0LF_1LB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA1RD_1RC1RE_0RD0RF_1RB0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_14 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LA0LD_0LE0LC_1RF0LG_0RA---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RA0RD_0RE0RC_1LF0RG_0LA---_0LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_15 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_0RF1RG_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_0LF1LG_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_16 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_17 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0LC_0RA1RE_0RG1LF_1LC1LE_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD0RC_0LA1LE_0LG1RF_1RC1RE_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_18 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_19 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0RA_1RE0RG_1LF1LE_0RD0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0LA_1LE0LG_1RF1RE_0LD0RF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_20 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD---_0LE0LD_1LF1RA_1RF0RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD---_0RE0RD_1RF1LA_1LF0LE_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LD_1RE0LD_0LC0RF_1RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1LD1RD_1LE0RD_0RC0LF_1LG---_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_22 : ~halts (TM_from_str "1RB1RB_0LC1LB_1RD0LD_0RE1LG_1LF0RB_1LA---_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1RB_1LD0RD_0LE1RG_1RF0LB_1RA---_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_23 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3021_24 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_0RE0LB_1RA0LF_1RD1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD1RC_0LE0RB_1LA0RF_1LD1LD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
