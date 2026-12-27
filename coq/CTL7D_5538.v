(* CTL7D_5538.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5538) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LF_1RA0RE_0LF0RG_1RD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RF_1LA0LE_0RF0LG_1LD1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LB_0RE1LC_0RB---_1LF0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RB_0LE1RC_0LB---_1RF0LG_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_0LE1LB_---1LF_0LB1RF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RD_0RE1RB_---1RF_0RB1LF_1RD0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_03 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LF1LD_0LE1LG_0RF---_1RG0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0RF1RD_0RE1RG_0LF---_1LG0LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_04 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LF1LD_1LE1LG_0RA---_1RE0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0RF1RD_1RE1RG_0LA---_1LE0LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_0LG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA1RF_0RG1RD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RG_1LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LG_1RA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_---1LD_0LE1LG_1RF0RF_0RB1LB_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_---1RD_0RE1RG_1LF0LF_0LB1RB_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LF0LD_1LE1LG_1RF0RB_---0RA_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RF0RD_1RE1RG_1LF0LB_---0LA_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_09 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LG_0LF---_1RC0RC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_0RE1RG_0RF---_1LC0LC_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE1LF_1RF0RE_0LG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE1RF_1LF0LE_0RG1LE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1RG_---0RF_1RD0RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE1LG_---0LF_1LD0LB_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_12 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RF1LD_1LE0LA_0LF1LG_1LB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LF1RD_1RE0RA_0RF1RG_1RB1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_13 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RB_1LE1RB_---1LF_1LG1RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LB_1RE1LB_---1RF_1RG1LB_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_14 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1LF_1RA1LE_---1RA_0RG0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1RF_1LA1RE_---1LA_0LG0RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5538_15 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1LF_1RE---_1RF1RD_0LG0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1RF_1LE---_1LF1LD_0RG0LB_0RC1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_16 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_0LE0RF_0LF0LG_1RA---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_0RE0LF_0RF0RG_1LA---_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_17 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LA1RD_1RE---_0RB0RE_1LG0RA_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RA1LD_1LE---_0LB0LE_1RG0LA_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_18 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1LF_1RA1LE_---1RA_0RG0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD1RF_1LA1RE_---1LA_0LG0RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_19 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD0RA_0LE---_1RC1LF_1LB0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1LD0LA_0RE---_1LC1RF_1RB0RG_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_20 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RD1RC_1LE1LF_1LA0RG_1LD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_0LD1LC_1RE1RF_1RA0LG_1RD1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_21 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_0LF1LC_0LD---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LA1RA_0RG1RE_0RF1RC_0RD---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_22 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0LF_1RC0LE_0RB1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0RF_1LC0RE_0LB1RG_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_23 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_1LE0LF_0LF0RA_0RB1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_1RE0RF_0RF0LA_0LB1RG_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5538_24 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_1LE0RA_1LG1RF_0RE0LF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_1RE0LA_1RG1LF_0LE0RF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
