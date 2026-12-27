(* CTL7D_4030.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4030) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_00 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LD---_0LG1RE_1LB0RF_1RE0RA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RD---_0RG1LE_1RB0LF_1LE0LA_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RE_1LF1LE_1LG0RA_1RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LE_1RF1RE_1RG0LA_1LA1LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_02 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RE1LD_0LC0RA_0RF1LD_1RG1RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LE1RD_0RC0LA_0LF1RD_1LG1LE_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_04 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1LD_0LE1RG_1RC0LF_0LA1RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LF1RD_0RE1LG_1LC0RF_0RA1LA_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_05 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RA1RD_1RE1LG_1LF0RC_1LB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_1LA1LD_1LE1RG_1RF0LC_1RB1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_06 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RC_1RE1LF_1RG0LA_1LA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD1LC_1LE1RF_1LG0RA_1RA1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_07 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RF_1LB---_1LB0LA_0RG0RE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1LF_1RB---_1RB0RA_0LG0LE_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_08 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1RE1RA_1LF---_1LB1LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1LE1LA_1RF---_1RB1RF_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4030_09 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LG_0LF1LC_1LA1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RG_0RF1RC_1RA1RD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1RB1RF_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1LB1LF_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LG_0LE0LC_1LA0RC_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RG_0RE0RC_1RA0LC_0LA1LE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RG_1LE1LF_0LA1RA_1LA---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LG_1RE1RF_0RA1LA_1RA---_1LB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_13 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0LA_1LA0RB_0LF0LF_1LG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0RA_1RA0LB_0RF0RF_1RG1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_14 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD0RB_1RE0LB_1RF---_1RG0RD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_0RD0LB_1LE0RB_1LF---_1LG0LD_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_15 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RB_1RE0LA_1LD0RF_1RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA1LB_1LE0RA_1RD0LF_1LG---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4030_16 : ~halts (TM_from_str "1RB0LD_0RC1RD_1RD0RA_1LE0RC_0LA1LF_1LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1LD0LA_1RE0LC_0RA1RF_1RD1RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LA_1LC0RF_0LG1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA0RA_1RC0LF_0RG1LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_18 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LA_1LC1RG_---1RB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA0RA_1RC1LG_---1LB_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_19 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LE0RF_0LG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RE0LF_0RG1LB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_20 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_1RB1RE_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_1LB1LE_0LA0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_21 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0LA_1LD1LE_1LA1RA_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0RA_1RD1RE_1RA1LA_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_22 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RB0RA_1LE0RD_0LF0LE_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LB0LA_1RE0LD_0RF0RE_1RA1RG_0LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1RE0RF_0RA---_1LB1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_1LE0LF_0LA---_1RB1LG_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4030_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG0LD_1LE0LF_1LF1LE_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG0RD_1RE0RF_1RF1RE_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
