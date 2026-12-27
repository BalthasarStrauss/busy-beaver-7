(* CTL7D_5541.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5541) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_00 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RA_---0LA_0RE1LF_0RF0LB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD1LA_---0RA_0LE1RF_0LF0RB_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_01 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD0RB_1LA---_1RD0LF_0LA1RA_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD0LB_1RA---_1LD0RF_0RA1LA_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD---_0RF1LA_0RC0LG_1RG1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD---_0LF1RA_0LC0RG_1LG1LF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_03 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LB0RE_0LE0LB_0RF0LC_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RB0LE_0RE0RB_0LF0RC_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5541_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD1RD_0RE1LA_1LF0LG_0RB---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0RD1LD_0LE1RA_1RF0RG_0LB---_0RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_1RC1LA_1LC1LG_---0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LF_1LC1RA_1RC1RG_---0LB_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_06 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RC_1LF1LA_0RB0LG_0LD0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0LC_1RF1RA_0LB0RG_0RD0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5541_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RD_0RE1LA_1RF0LG_1RB---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD1LD_0LE1RA_1LF0RG_1LB---_0RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_0LF1LE_---0RC_0RG1LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_0RF1RE_---0LC_0LG1RA_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_09 : ~halts (TM_from_str "1RB0LF_0LC0LB_1LD1RD_1RC1RE_0RC1LA_---1LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RB_1RD1LD_1LC1LE_0LC1RA_---1RG_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_10 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LE1LD_1RE1LC_1LG1RA_0RA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RE1RD_1LE1RC_1RG1LA_0LA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RA1RD_1LE1LB_0LG1LF_0RB0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LA1LD_1RE1RB_0RG1RF_0LB0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_0LE0RE_1LG0RF_1LD0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LB_0RE0LE_1RG0LF_1RD0LA_0RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1RE0LA_1LA1RD_0RB1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LB_1LE0RA_1RA1LD_0LB1RG_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE1LG_1LA0LE_0RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE1RG_1RA0RE_0LG0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LC1LD_1RE1LD_1LG1RA_0RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RC1RD_1LE1RD_1RG1LA_0LA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_16 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD---_1RE0RE_1LA0RB_0LF1RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD---_1LE0LE_1RA0LB_0RF1LA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_17 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LC1LA_1RB0LE_0RB1LE_1LD0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RC1RA_1LB0RE_0LB1RE_1RD0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_18 : ~halts (TM_from_str "1RB0LF_1LB1LC_1RD0LA_---1RE_0RG0LF_0RD1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_1LD0RA_---1LE_0LG0RF_0LD1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_19 : ~halts (TM_from_str "1RB0LF_1LC---_1LE1RD_1LE1RE_1LF0RA_0RG0LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RE1LD_1RE1LE_1RF0LA_0LG0RA_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_20 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LD_1LE0RG_0LF0LB_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RD_1RE0LG_0RF0RB_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_21 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LD1LC_1RE0LC_1RF---_0RB1RG_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_22 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RG1LD_1LE1LA_1RB0LC_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LG1RD_1RE1RA_1LB0RC_1LA0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LE0LA_0LA1RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5541_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA0LG_1RD0LF_0LC0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA0RG_1LD0RF_0RC0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
