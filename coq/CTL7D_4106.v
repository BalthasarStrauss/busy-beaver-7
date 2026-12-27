(* CTL7D_4106.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4106) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RE0LD_1LB0RG_0RA1RD_---1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1LE0RD_1RB0LG_0LA1LD_---1RD_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_01 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RF_1LE0RG_1LF0LF_1RC0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LF_1RE0LG_1RF0RF_1LC0RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_02 : ~halts (TM_from_str "1RB1RC_0RC0LG_0LD0LF_0LE0RE_0RA1LF_1LD1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_0RD0RF_0RE0LE_0LA1RF_1RD1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_03 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD1LC_1RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LC_1LD1RC_1LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_04 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD1RB_1RE0LD_1LG1RF_1RC---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD1LB_1LE0RD_1RG1LF_1LC---_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_05 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LE1LG_1LF1LE_1LB0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1LA_0RE1RG_1RF1RE_1RB0RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_06 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0RB_1LB0LA_0LE0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0LB_1RB0RA_0RE0RG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_07 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0LG_0LE0RC_1LF0LC_1LB---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0RG_0RE0LC_1RF0RC_1RB---_0LA1RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_08 : ~halts (TM_from_str "1RB1RC_0RC1RA_1RD0LF_1RE1LD_1LC0RG_1RA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1LD0RF_1LE1RD_1RC0LG_1LA1RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_09 : ~halts (TM_from_str "1RB1RC_0RC1RC_1LD0RD_0LA0LE_1RF1LG_1RB---_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LC_1RD0LD_0RA0RE_1LF1RG_1LB---_0RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4106_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_1LC1LE_0LB0LC_1RD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA0RD_1RC1RE_0RB0RC_1LD1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_11 : ~halts (TM_from_str "1RB1RC_1LB0RA_1RD0LF_1LE0LC_1RD1LA_---1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1LD0RF_1RE0RC_1LD1RA_---1RG_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_12 : ~halts (TM_from_str "1RB1RC_1LC---_1LG1RD_0RC1LE_---0LF_1RD0LD_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RG1LD_0LC1RE_---0RF_1LD0RD_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_13 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RE0LD_0LC1LG_0RF---_0RD0RA_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_1LE0RD_0RC1RG_0LF---_0LD0LA_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_14 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LB1LD_0LE0RG_1RF1LD_0RA---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0RB1RD_0RE0LG_1LF1RD_0LA---_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_15 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF1RD_---1LE_1RF0LE_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF1LD_---1RE_1LF0RE_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_16 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD1LC_0RA0LG_1RB0RF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD1RC_0LA0RG_1LB0LF_1LA1LB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_17 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LB_0RE0RC_1LF0LC_1LG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RB_0LE0LC_1RF0RC_1RG1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4106_18 : ~halts (TM_from_str "1RB1RC_1RC1LA_1RD0LF_0RE0RG_1RF0LA_1LB1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RA_1LD0RF_0LE0LG_1LF0RA_1RB1RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_19 : ~halts (TM_from_str "1RB1RC_1RC1LC_0LD0RA_1LE0RD_1LF0LG_1LB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RC_0RD0LA_1RE0LD_1RF0RG_1RB0RE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_20 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_1RA1LE_0LG0LF_1RB0LD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---1RD_1LA1RE_0RG0RF_1LB0RD_0RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_21 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD---_1LE0RF_1LF0RB_1RA1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RB_1RD---_1RE0LF_1RF0LB_1LA1RG_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_22 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RA_1LE0LC_1LG1LF_1LE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1RD0LA_1RE0RC_1RG1RF_1RE---_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_23 : ~halts (TM_from_str "1RB1RD_1LC---_0LD0LC_1RE0LG_1RF1RA_1RF0RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RD0RC_1LE0RG_1LF1LA_1LF0LA_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4106_24 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RA_1LE0RA_1LF1LD_0RF0LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RG0LA_1RE0LA_1RF1RD_0LF0RC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
