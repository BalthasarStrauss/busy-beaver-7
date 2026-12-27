(* CTL7D_5537.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5537) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5537_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA0RE_0RC0RG_1RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA0LE_0LC0LG_1LA1LF_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD---_1LE0RG_0RB0LF_1LD0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD---_1RE0LG_0LB0RF_1RD0RD_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_02 : ~halts (TM_from_str "1RB0LA_1LC0LD_0RE1LA_1LG1RE_0RF0LC_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0LE1RA_1RG1LE_0LF0RC_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_03 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_04 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LA_1LE0RA_1LF0LF_0RB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RA_1RE0LA_1RF0RF_0LB0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_05 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD0RG_1LA0LE_---1LF_1LC0LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_0RD0LG_1RA0RE_---1RF_1RC0RC_0LC1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5537_06 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD0RB_1LF1LB_0RA0LD_---0LG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD0LB_1RF1RB_0LA0RD_---0RG_0LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_07 : ~halts (TM_from_str "1RB0LB_0LC---_1RF0RD_1LE1LG_0RF0LD_0LG1RC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1LF0LD_1RE1RG_0LF0RD_0RG1LC_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG1LD_1LA0LF_1RB1RA_1LA---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG1RD_1RA0RF_1LB1LA_1RA---_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_09 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA1LF_1LC0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LD_0LB1RE_1RA1RF_1RC0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_10 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD0LC_0RE---_1LF1RE_1LD1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0LD0RC_0LE---_1RF1LE_1RD1RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0RG_1LB0LF_1LD1RA_0RC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD0LG_1RB0RF_1RD1LA_0LC0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_12 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RE_0LD1RB_1RF0LF_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LE_0RD1LB_1LF0RF_0LB0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_13 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RE0RD_0RC---_1LF0RF_0LG1RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0LE0LD_0LC---_1RF0LF_0RG1LA_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_14 : ~halts (TM_from_str "1RB0LB_1LC1RA_0RG1LD_1LA1LE_0LF0LC_1RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0LG1RD_1RA1RE_0RF0RC_1LG0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5537_15 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RB1LD_1RA0LF_1RA0RB_---0LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LB1RD_1LA0RF_1LA0LB_---0RG_0RD1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_16 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD1RB_1LE1LC_0LG1LF_1RC1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD1LB_1RE1RC_0RG1RF_1LC1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_17 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RF1LD_0RE1LC_1LG1RA_---1RE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LF1RD_0LE1RC_1RG1LA_---1LE_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_18 : ~halts (TM_from_str "1RB0LC_0LC1RA_1LG1LD_0LE0LF_1RF0RF_0RB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_1RG1RD_0RE0RF_1LF0LF_0LB1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_19 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RG_1LD1LE_1RF1LC_---1RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LG_1RD1RE_1LF1RC_---1LA_1LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_20 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1LE_0LE---_1LF1LA_1RC0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1RE_0RE---_1RF1RA_1LC0LG_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_21 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1LE_1RC0RG_1LC1LA_0RC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1RE_1LC0LG_1RC1RA_0LC1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5537_22 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RF_0LE0LD_0RB1LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1LF_0RE0RD_0LB1RD_0LA1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_23 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RC1LD_1RB0LF_1RD1RA_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LC1RD_1LB0RF_1LD1LA_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5537_24 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD1RB_1LE1RC_---0LF_0RC0LE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RG_1LD1LB_1RE1LC_---0RF_0LC0RE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
