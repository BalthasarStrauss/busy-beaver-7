(* CTL7D_4566.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4566) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_0LE0LD_0RC1LF_1LG0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_0RE0RD_0LC1RF_1RG0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_01 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LA_1LD0LE_1LF1LE_0RB---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RA_1RD0RE_1RF1RE_0LB---_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_02 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD1LA_---0LE_1LE0LF_0LG1LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD1RA_---0RE_1RE0RF_0RG1RF_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_03 : ~halts (TM_from_str "1RB0RC_1LC0LB_1LD0LB_1RD0RE_0RA1RF_0RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1RD0RB_1LD0LE_0LA1LF_0LA1LG_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_04 : ~halts (TM_from_str "1RB0RC_1RC0LA_0LD1LG_1LD0LE_0LF1LE_1RG---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_0RD1RG_1RD0RE_0RF1RE_1LG---_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_05 : ~halts (TM_from_str "1RB0RD_1RC0LG_0RD1RF_1LE0LA_0LF---_0RB0LB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0LD1LF_1RE0RA_0RF---_0LB0RB_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_06 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD0LA_0LB1RE_1LF0RA_0LG1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD0RA_0RB1LE_1RF0LA_0RG1RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_07 : ~halts (TM_from_str "1RB0RE_1LC---_1RE0LD_0LC1LD_1RF1LG_0RA0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LE0RD_0RC1RD_1LF1RG_0LA0RG_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_---0LD_1LE1RF_1RA0LB_1RD0RE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_---0RD_1RE1LF_1LA0RB_1LD0LE_1LF1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LF1LD_0LE0LB_0LC0RC_1RA1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RF1RD_0RE0RB_0RC0LC_1LA1LC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_10 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD0LC_0LE0LG_1RA---_1RF0RD_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD0RC_0RE0RG_1LA---_1LF0LD_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4566_11 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_0RE0LC_0LA0LC_1LE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA1RD_0LE0RC_0RA0RC_1RE1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LC1LD_0LE0LD_1RF---_0RB1RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RC1RD_0RE0RD_1LF---_0LB1LG_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1RD_1RC0LB_0RC1LB_0RD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1LD_1LC0RB_0LC1RB_0LD1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA0LE_0RF0LF_0RC1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA0RE_0LF0RF_0LC1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA0LE_0RG1LA_0LE0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA0RE_0LG1RA_0RE0RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_16 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD1LA_0LE0RB_0LE1LF_0LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD1RA_0RE0LB_0RE1RF_0RA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_17 : ~halts (TM_from_str "1RB1LA_1LB1LC_1LA1LD_1RE0LE_---1RF_0RG0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1RC_1RA1RD_1LE0RE_---1LF_0LG0LF_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_18 : ~halts (TM_from_str "1RB1LA_1LC0LE_0RB0LD_1RD0LB_1RF1RC_1RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0LB0RD_1LD0RB_1LF1LC_1LG---_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_19 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RD0LD_1RE0LB_0LA0RF_1RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1LD0RD_1LE0RB_0RA0LF_1LG1LC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_20 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LD0RD_1RF0LE_0RC1LG_---1RC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LA_1RD0LD_1LF0RE_0LC1RG_---1LC_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_21 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LD0RD_1RF0LE_0RC1LG_---1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LA_1RD0LD_1LF0RE_0LC1RG_---1LC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_22 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1LA0RE_1RD1RF_0RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1RA0LE_1LD1LF_0LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_23 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1RG_1LD0LE_1LF---_0LA1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD1LG_1RD0RE_1RF---_0RA1RE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4566_24 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LB_1LA0LB_1RF0RG_1LE0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD1RB_1RA0RB_1LF0LG_1RE0LA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
