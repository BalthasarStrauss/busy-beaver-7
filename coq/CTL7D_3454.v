(* CTL7D_3454.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3454) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_00 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RD0LC_1RE1RF_1LB1RC_1LA1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LD0RC_1LE1LF_1RB1LC_1RA1LD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3454_01 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0RF_1LD1LB_0LA1LE_0RD0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0LF_1RD1RB_0RA1RE_0LD0RB_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_02 : ~halts (TM_from_str "1RB1LG_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_03 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RB_1LF0LE_---0LF_1LA1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LB_1RF0RE_---0RF_1RA1RF_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_04 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RD_0RF1LE_0RF0LB_0LF0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB0LD_0LF1RE_0LF0RB_0RF0RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_05 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_1RF0RC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LE_1LF0LC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_06 : ~halts (TM_from_str "1RB1RA_0LC0RE_0RD0LB_1LE1RG_1LF0RC_1LC1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_0LD0RB_1RE1LG_1RF0LC_1RC1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_07 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RA1LD_1LB0LF_0RB0LC_1LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LA1RD_1RB0RF_0LB0RC_1RG1RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_08 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RF_1LE1LD_1RA0LE_0RG0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LF_1RE1RD_1LA0RE_0LG0LE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_09 : ~halts (TM_from_str "1RB1RA_0RC0LF_0RD0LA_1RE1LG_1LF0LE_0RA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_0LD0RA_1LE1RG_1RF0RE_0LA1RD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_10 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1RB_1LE---_1LF0RD_0LA1LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_0LD1LB_1RE---_1RF0LD_0RA1RG_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_11 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LC1LD_0RE1RF_---1RA_1RA0LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RC1RD_0LE1LF_---1LA_1LA0RG_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3454_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE1RD_1LB0LD_0RB1RF_1RG1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE1LD_1RB0RD_0LB1LF_1LG1LC_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LD1LB_1LE1LF_1RA1LE_---0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RD1RB_1RE1RF_1LA1RE_---0RG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1RA0LC_0RF1RG_1LD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1LA0RC_0LF1LG_1RD0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3454_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1LF_1LG0RD_0LB0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD1RB_1LA1RF_1RG0LD_0RB0RE_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_0RF1RG_1LG0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_0LF1LG_1RG0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF1RG_1LA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF1LG_1RA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_18 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_19 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LD0LC_0LE0LC_1LF1LE_0RA0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RD0RC_0RE0RC_1RF1RE_0LA0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_20 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_0RE0LC_1LD0LB_1RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LF0RD_0LE0RC_1RD0RB_1LA0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_21 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RE0LD_1RE0LF_1LA0LD_0RG0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_0LE0RD_1LE0RF_1RA0RD_0LG0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3454_22 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA0LD_1RA1LF_1RB1RG_0LE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA0RD_1LA1RF_1LB1LG_0RE0RC_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_23 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG1RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3454_24 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LC0LC_1LA0RF_1LF1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_1RC0RC_1RA0LF_1RF1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
