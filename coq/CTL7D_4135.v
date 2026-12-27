(* CTL7D_4135.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4135) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4135_00 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LA1LD_1LB1RE_0LB0RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1RA1RD_1RB1LE_0RB0LF_1LG1LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE1LD_1LC1LB_1LF1RE_---0RB_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE1RD_1RC1RB_1RF1LE_---0LB_0LC0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_0RA0LG_1RB0RF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD1RC_0LA0RG_1LB0LF_1LA1LB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE0LD_0LC0RA_1RF0RC_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE0RD_0RC0LA_1LF0LC_0LA1LB_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LD0LC_1RE1LB_1LF---_1RA0RB_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0RD0RC_1LE1RB_1RF---_1LA0LB_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4135_05 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0LF_1LF1LE_1LD0LE_1RA0LA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD0RF_1RF1RE_1RD0RE_1LA0RA_0LE0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RE_0LA1LE_0RA1RF_---0LB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LE_0RA1RE_0LA1LF_---0RB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1LA_1RE0LC_0RC0RF_1RE1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1RA_1LE0RC_0LC0LF_1LE1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LA1LE_1RB0LF_1RG0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RA1RE_1LB0RF_1LG0RE_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_09 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0LE_1RF0LC_1LF1LC_1RA0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0RE_1LF0RC_1RF1RC_1LA0LD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_1LE1RA_1RG1LB_---0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD1RC_1RE1LA_1LG1RB_---0RD_0LA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_11 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RC_0LE0LD_1LB0LF_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LC_0RE0RD_1RB0RF_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_12 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_13 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_1RA0LE_1LD0LD_1LG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_1LA0RE_1RD0RD_1RG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_14 : ~halts (TM_from_str "1RB0RG_1RC1RB_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_15 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_16 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD---_0RF0LE_0LD1LD_1RF1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD---_0LF0RE_0RD1RD_1LF1RG_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_17 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD---_0LE1LE_0RF0LD_1RF1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD---_0RE1RE_0LF0RD_1LF1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_18 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_19 : ~halts (TM_from_str "1RB1LA_0LC0RE_0LD1LC_0RA0LE_1RF0RG_1RD---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_0RD1RC_0LA0RE_1LF0LG_1LD---_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_20 : ~halts (TM_from_str "1RB1LA_0LC1LG_1LA0LD_1LE0RE_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RG_1RA0RD_1RE0LE_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_21 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LA1LD_1RE1LE_0LC1LB_0RG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1RA1RD_1LE1RE_0RC1RB_0LG0LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_22 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RF_1LE0LA_0LG0RF_1LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LF_1RE0RA_0RG0LF_1RC0RD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4135_23 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1RE0LC_---1RF_1RB1RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_1LE0RC_---1LF_1LB1LG_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4135_24 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD0LA_1LE1RC_1LF1LB_0LA---_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD0RA_1RE1LC_1RF1RB_0RA---_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
