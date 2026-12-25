(* CTL7D_1030.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1030) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_00 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_---1RE_1LF1RE_1LE0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_---1LE_1RF1LE_1RE0RG_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_01 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_1RE1RC_1RA0RB_1LG1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_1LE1LC_1LA0LB_1RG1RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_02 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_1LB0RD_0LG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_1RB0LD_0RG0LB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_03 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LB_1RA0RC_1LD1LB_1RB0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LD0RB_1LA0LC_1RD1RB_1LB0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1030_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_0LC1LD_1RA1RB_0RB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_0RC1RD_1LA1LB_0LB1RG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1030_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LD_0LE1LF_1RA1LG_1RE0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD1RD_0RE1RF_1LA1RG_1LE0RE_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LG1LA_1RB1RE_1RD0LC_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RG1RA_1LB1LE_1LD0RC_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA0RB_1RE1LC_0RB0RA_1LG---_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LA0LB_1LE1RC_0LB0LA_1RG---_0RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1RD_0RC0LC_1LF0RD_0LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1LD_0LC0RC_1RF0LD_0RG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA1LD_1LE---_1LA0RG_0RB1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA1RD_1RE---_1RA0LG_0LB1LG_1RG0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_0RE0LE_0LB1LF_1LA0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---1RD_0LE0RE_0RB1RF_1RA0RG_1LB1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1LE0LA_0RA0LD_1RG---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RC_1RE0RA_0LA0RD_1LG---_0LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_13 : ~halts (TM_from_str "1RB0LF_1LC1LG_---1LD_1RE0LA_1RA0RA_0RD0LB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_---1RD_1LE0RA_1LA0LA_0LD0RB_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_1LE1LD_1LC1RG_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_1RE1RD_1RC1LG_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_15 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_0LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_0RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_16 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0LC0RE_1LB1RE_0LG0LB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0RC0LE_1RB1LE_0RG0RB_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1030_17 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RB_0LE0RA_1LF1LD_1LG0RE_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LB_0RE0LA_1RF1RD_1RG0LE_0LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_18 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1LF_1RE0RG_1LF0RA_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1RF_1LE0LG_1RF0LA_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LB_0LE1LD_0RF0LC_1LG---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RB_0RE1RD_0LF0RC_1RG---_0RA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_0LB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RD_1RE0LD_1LA1RC_1RA1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LD_1LE0RD_1RA1LC_1LA1RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_22 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RA_0LF1LA_0LA0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LA_0RF1RA_0RA0RG_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1030_23 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RG_1RE0LD_1LF0RF_1RA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LG_1LE0RD_1RF0LF_1LA1RD_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1030_24 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RA_1RE0RA_1RF---_1LB0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LA_1LE0LA_1LF---_1RB0RG_0RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
