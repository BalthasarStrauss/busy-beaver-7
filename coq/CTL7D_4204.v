(* CTL7D_4204.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4204) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RA0LD_0RE1LF_1LB0RA_0LE1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LA0RD_0LE1RF_1RB0LA_0RE1LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LA_1RE0LC_0RF1LD_0LG1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RA_1LE0RC_0LF1RD_0RG1LA_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_1LE0RC_0RG1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_1RE0LC_0LG1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RG_0LE---_1LF1LE_0RA1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LG_0RE---_1RF1RE_0LA1RD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RF_1LE0LA_1LE1LC_0RD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LF_1RE0RA_1RE1RC_0LD1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RF_1LE1RB_1LF1RD_0LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LF_1RE1LB_1RF1LD_0RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_07 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0RA_0LE0RD_1LF0LB_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RD0LA_0RE0LD_1RF0RB_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_08 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RD1LA_1LE1RD_---0LF_1RC1RB_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_0LD1RA_1RE1LD_---0RF_1LC1LB_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_09 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RD1LB_0RA1RD_---1LF_0RD1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LD1RB_0LA1LD_---1RF_0LD1RC_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_10 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LA1RD_1RF1LE_1LB0RD_1RC1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RA1LD_1LF1RE_1RB0LD_1LC1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1RD_1LG1LE_---0LF_1RF0RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1LD_1RG1RE_---0RF_1LF0LB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LC0LD_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RC0RD_0LG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_0LC1LG_0RF1RA_---1RE_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_0RC1RG_0LF1LA_---1LE_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE1RB_0LE1RF_1RA---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE1LB_0RE1LF_1LA---_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_15 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0RD_0RE1LD_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---0LD_0LE1RD_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LB_1RE---_1LF1RE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RB_1LE---_1RF1LE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LB_1LE0RC_0LA1LA_1RE1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RB_1RE0LC_0RA1RA_1LE1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4204_18 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0LB_1RA1RE_0RD1RF_1RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1LD0RB_1LA1LE_0LD1LF_1LG0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LD_1LE0RG_1LF0LC_0RA---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD1RD_1RE0LG_1RF0RC_0LA---_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_20 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LF0LD_0LE0RB_0RB0RA_1LA1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RF0RD_0RE0LB_0LB0LA_1RA1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_21 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LF0LD_1RA0RE_1LC1RE_0LA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RF0RD_1LA0LE_1RC1LE_0RA0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_22 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD1RD_1RB0LB_1RF---_1LG0RC_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD1LD_1LB0RB_1LF---_1RG0LC_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_23 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LD_1LE0RF_0LA0RC_1LE1RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RD_1RE0LF_0RA0LC_1RE1LA_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4204_24 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD1LE_1LC1RD_1LF0RB_---0LA_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD1RE_1RC1LD_1RF0LB_---0RA_0RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
