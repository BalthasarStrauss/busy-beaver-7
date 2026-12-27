(* CTL7D_3640.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3640) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_00 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LE0LD_1LC0RE_1RF0LG_1RB0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RE0RD_1RC0LE_1LF0RG_1LB0LD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_01 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_1RF0RG_0LE0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_1LF0LG_0RE0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LG1LD_1LE0LC_1LA0LE_0RE0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RG1RD_1RE0RC_1RA0RE_0LE0LB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_03 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0LF_1RE0RC_1LF1RG_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD0RF_1LE0LC_1RF1LG_1RC0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_04 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE0RF_1LC1LE_---1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE0LF_1RC1RE_---1RG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3640_05 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD1RF_0RB1RE_1LA1LB_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD1LF_0LB1LE_1RA1RB_0LD1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_06 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD0LC_1RE1RG_1LC1LF_0RF1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0LD0RC_1LE1LG_1RC1RF_0LF1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_07 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0LA_0LE0LD_1LF1LC_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0RA_0RE0RD_1RF1RC_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_08 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LC_0RB1LE_0LF1RF_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RC_0LB1RE_0RF1LF_1LA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_1RC0LE_1RE0LF_0LD1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LA_1LC0RE_1LE0RF_0RD1RC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_10 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LE_1RA0LE_1RD0LC_0RG---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1RE_1LA0RE_1LD0RC_0LG---_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LC0RD_0RE---_1RF0LG_1LG0LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RC0LD_0LE---_1LF0RG_1RG0RF_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_12 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LG0LD_1LE0LB_1RF1LE_1LB0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1RC_1RG0RD_1RE0RB_1LF1RE_1RB0LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_13 : ~halts (TM_from_str "1RB1RB_1LC0LC_1LD1LB_1RE0RA_0LA1RF_1RG0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_1RD1RB_1LE0LA_0RA1LF_1LG0LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3640_14 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_0LG1RD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3640_15 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RG1LD_1LE0LC_1LF0LB_1RC0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1LG1RD_1RE0RC_1RF0RB_1LC0LF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_16 : ~halts (TM_from_str "1RB1RB_1LC1LB_0RE0LD_1LA0LG_1RF1LE_1LB0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RB_0LE0RD_1RA0RG_1LF1RE_1RB0LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3640_17 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LG_1LA1LB_1LC0RA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RG_1RA1RB_1RC0LA_1RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_18 : ~halts (TM_from_str "1RB1RB_1RC---_0LD0RD_1RF0LE_1LD1LE_0RA0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_0RD0LD_1LF0RE_1RD1RE_0LA0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_19 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD1RC_1LE0RF_1LA1LF_1LG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1LD1LC_1RE0LF_1RA1RF_1RG0LB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_20 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LC1RD_---1RE_1LF1RB_1LG0LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RC1LD_---1LE_1RF1LB_1RG0RF_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_21 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_22 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_1RE0LD_1LF0RF_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LE_1LE0RD_1RF0LF_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_23 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD---_1RE1RD_1LF0RA_1RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD---_1LE1LD_1RF0LA_1LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3640_24 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LE_1RA1LC_1LC0RD_1RD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD0RE_1LA1RC_1RC0LD_1LD1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
