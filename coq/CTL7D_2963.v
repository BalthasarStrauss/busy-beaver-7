(* CTL7D_2963.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2963) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_1LF0RB_1LF0RB_0LG1LD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_1RF0LB_1RF0LB_0RG1RD_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_01 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RG_1LE1RA_0LF---_1RC0LA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LG_1RE1LA_0RF---_1LC0RA_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_02 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2963_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD1RA_1RE0RD_0LA1LB_0RA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD1LA_1LE0LD_0RA1RB_0LA0RG_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_04 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RA1LE_---0LF_1RG0LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD1RC_1LA1RE_---0RF_1LG0RD_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_1RE0LB_1RB0RF_0RA0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_1LE0RB_1LB0LF_0LA0LB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_06 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RF1RD_0RE1LF_0LC1RE_1LD1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_1LF1LD_0LE1RF_0RC1LE_1RD1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_07 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RE1RD_1LE0RF_1RA1LA_1RC---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LE1LD_1RE0LF_1LA1RA_1LC---_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_08 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RC_1LE1LE_1RF1LA_---0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD1LC_1RE1RE_1LF1RA_---0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2963_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD1RA_0RE1LA_1LF---_1LG0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD1LA_0LE1RA_1RF---_1RG0LE_1RA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_10 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1RC_1LE0RG_1LF0LE_---0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1LC_1RE0LG_1RF0RE_---0RA_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2963_11 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0RA_1RE1LF_1LA1RC_1RE1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RD0LA_1LE1RF_1RA1LC_1LE1RB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_12 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD---_1RE0RA_0RA0RF_1LG0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD---_1LE0LA_0LA0LF_1RG0LD_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_13 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1RD_1LE---_1LG1RF_1RG1RB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1LD_1RE---_1RG1LF_1LG1LB_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_14 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LE1LD_1LC0RG_0LF0RF_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RE1RD_1RC0LG_0RF0LF_1LA0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2963_15 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LB0RD_---1RE_1LF1RF_1RC1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RB0LD_---1LE_1RF1LF_1LC1LA_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_16 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1LD_1RE1LC_1RA0LF_---0LD_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1RD_1LE1RC_1LA0RF_---0RD_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LC0LB_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RC0RB_0LG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0RD_1RC0LC_0RF---_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE0LD_1LC0RC_0LF---_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_0RD0LE_1RF1RA_1LA0LB_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_0LD0RE_1LF1LA_1RA0RB_1RF0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LA_1LD1RF_0RA1RB_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RA_1RD1LF_0LA1LB_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LF_1RF1LE_0LC1RB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RF_1LF1RE_0RC1LB_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LC---_1LA1RE_1RF0RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_0RC---_1RA1LE_1LF0LE_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_23 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD0LC_1RD0RE_1LF1RE_1LC1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RD0RC_1LD0LE_1RF1LE_1RC1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2963_24 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD0LB_0RE0RC_1LF1RA_0LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1LD0RB_0LE0LC_1RF1LA_0RC0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
