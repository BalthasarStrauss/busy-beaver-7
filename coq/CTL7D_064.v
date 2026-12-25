(* CTL7D_064.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 64) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LA_1LA0LE_1LC1LD_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RA_1RA0RE_1RC1RD_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LD1LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RA0RE_1RD1RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RA_1LA0LE_1LD1LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LA_1RA0RE_1RD1RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_064_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RE_1LC0LF_---1RF_1LA0RG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0LE_1RC0RF_---1LF_1RA0LG_1RF1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_064_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RE_1LD1LE_0LF1RA_0RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0LE_1RD1RE_0RF1LA_0LB0RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_05 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_0RG1LB_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_0LG1RB_0RE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_0RG1LC_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_0LG1RC_0RE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RG_1RF0LD_1LD1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LG_1LF0RD_1RD1LA_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RD_0LA1RG_0LF0RC_1RA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LD_0RA1LG_0RF0LC_1LA1RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_09 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RC_0LE0RF_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LC_0RE0LF_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_0RC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_0LC1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_1RF1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_1LF1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_12 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RA_1LA---_0LF0LA_0RA0LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LA_1RA---_0RF0RA_0LA0RD_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1RG_1LE0RE_0LF0LE_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1LG_1RE0LE_0RF0RE_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RG_1LE---_1LF0LD_0LG0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LG_1RE---_1RF0RD_0RG0RC_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_15 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RF_0LE---_1LF0LA_1RG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LF_0RE---_1RF0RA_1LG0RA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1RE0LA_1LF---_1LE0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1LE0RA_1RF---_1RE0RG_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_17 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0RF_0LA1LG_1LF---_1LD1RB_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0LF_0RA1RG_1RF---_1RD1LB_0RF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_18 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_19 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RE_1LA---_0LF0LA_0RA0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LE_1RA---_0RF0RA_0LA0RD_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_20 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0LB_1LD0LF_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD1LF_0RA0RB_1RD0RF_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_21 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0LB_1LD1RC_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD1LF_0RA0RB_1RD1LC_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_22 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD---_1LD0LE_1RA0LA_1RD0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD---_1RD0RE_1LA0RA_1LD0LG_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LA_1LA0RD_0LF0LE_1RG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RA_1RA0LD_0RF0RE_1LG1RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_064_24 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD---_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD---_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
