(* CTL7D_6393.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6393) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LA_1RE0RB_1RF1RE_1LA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RA_1LE0LB_1LF1LE_1RA1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RC1LF_0RD---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RG_0LC1RF_0LD---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE1LG_0RB0LF_1LA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE1RG_0LB0RF_1RA---_0LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_03 : ~halts (TM_from_str "1RB0LC_1LA1RA_1LD1LG_0RE0LE_0LF1RE_0LA0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1RD1RG_0LE0RE_0RF1LE_0RA0LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RA_0LC1LE_0RC1LF_0RF0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1RD1LA_0RC1RE_0LC1RF_0LF0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LD_1LA0RG_0LE1RF_1RC1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0RD_1RA0LG_0RE1LF_1LC1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6393_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RE_0LC0RG_1LF0RF_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LE_0RC0LG_1RF0LF_1RA0RD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LD1LE_1RG1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RD1RE_1LG1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_09 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1LF_1LE---_0LE1RA_1LB1RF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1RF_1RE---_0RE1LA_1RB1LF_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RF_1LE0LG_0RB1LA_1LC0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LF_1RE0RG_0LB1RA_1RC0RE_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LA0RG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_12 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_1LG1LC_0RG0LA_0RE1LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_1RG1RC_0LG0RA_0LE1RC_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_13 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1RB_0LE0LF_0RB1LA_---0LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD1LB_0RE0RF_0LB1RA_---0RE_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_14 : ~halts (TM_from_str "1RB0LG_1LC---_1LC1LD_1RE0RA_1LD1RF_1RA0RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RC1RD_1LE0LA_1RD1LF_1LA0LF_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_15 : ~halts (TM_from_str "1RB0LG_1LC1LG_0RD0LB_1RA0RE_0RF0RD_---1RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0LD0RB_1LA0LE_0LF0LD_---1LC_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_16 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0RC_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_17 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RE_---1RE_1LF0RE_1LG0LB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LE_---1LE_1RF0LE_1RG0RB_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LB_1LE0LC_1LA1LG_1LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RB_1RE0RC_1RA1RG_1RD0LA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0RA1RB_0LE0RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0LA1LB_0RE0LF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_20 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LB_1LE0LC_1LF1LA_0RB---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RB_1RE0RC_1RF1RA_0LB---_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LB_1LE0LC_1RE1LF_---1LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RB_1RE0RC_1LE1RF_---1RA_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_22 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD0RF_1LE---_0LE1RA_0RB0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_0LD0LF_1RE---_0RE1LA_0LB0LF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6393_23 : ~halts (TM_from_str "1RB0RB_0RC1RG_0RD0RA_0RE1LG_1LF---_0LF1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_0LD0LA_0LE1RG_1RF---_0RF1LA_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6393_24 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE1LD_1LB---_0RA1LF_0LG1LC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_0RE1RD_1RB---_0LA1RF_0RG1RC_1LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
