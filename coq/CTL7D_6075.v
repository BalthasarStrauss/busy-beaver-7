(* CTL7D_6075.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6075) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_00 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0LG_0LD1RA_1LE0RF_0RB1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0RG_0RD1LA_1RE0LF_0LB1LC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_01 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_1LE0LG_---0LF_1RB0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RB1LC_1RE0RG_---0RF_1LB0LB_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_02 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LG1LD_0RE1RF_1LG0RF_1RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RG1RD_0LE1LF_1RG0LF_1LD0RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_03 : ~halts (TM_from_str "1RB1LB_1LC---_1RG1LD_1LE0RC_1LF0LC_0RA0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1LG1RD_1RE0LC_1RF0RC_0LA0LG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_04 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RF0RD_0RG1RE_1RC1RD_1LF1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LF0LD_0LG1LE_1LC1LD_1RF1RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6075_05 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LB_0RB1LG_0RA0LF_1RA0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RB_0LB1RG_0LA0RF_1LA0RC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_06 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA1RD_0RE1LD_---0RF_1RA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA1LD_0LE1RD_---0LF_1LA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_07 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0LE_1RE1RC_0LA0RB_---0LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0RE_1LE1LC_0RA0LB_---0RG_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_08 : ~halts (TM_from_str "1RB1LB_1RC1RG_0LD1RE_1RC1LD_1RA0LF_0RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_0RD1LE_1LC1RD_1LA0RF_0LB1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_09 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RF_1RG1RE_0RB---_1RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LF_1LG1LE_0LB---_1LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LG_0LE---_0RE1RF_1LA0RB_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RG_0RE---_0LE1LF_1RA0LB_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD---_0LB1LG_1LF0RF_1LA0RE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD---_0RB1RG_1RF0LF_1RA0LE_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_12 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RF_1LE1RG_0LD0LA_0RB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LF_1RE1LG_0RD0RA_0LB0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_13 : ~halts (TM_from_str "1RB1LC_0RC1RD_0RD0RF_1LE0RG_0LE1RA_1LF0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0LD0LF_1RE0LG_0RE1LA_1RF0LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6075_14 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LA_0RE1RD_1RF0LG_1LG0RC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0LD0RA_0LE1LD_1LF0RG_1RG0LC_0RA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_15 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LG_1RE1RD_1LF1RB_0RE0LA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0LD0RG_1LE1LD_1RF1LB_0LE0RA_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_16 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_0RF1RE_1LB0LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_0LF1LE_1RB0RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_17 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_1RF1RE_0RA1LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_1LF1LE_0LA1RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_18 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RB_1RA1LF_1LC1RE_0LG1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LB_1LA1RF_1RC1LE_0RG1RB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_19 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_1RA0RE_1RG0LF_1RA1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_1LA0LE_1LG0RF_1LA1LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1LF_1LE1RD_0LA1RB_0LG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD1RF_1RE1LD_0RA1LB_0RG0LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_0LE---_0RF0RB_0RE1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RG_0RE---_0LF0LB_0LE1LE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_22 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE0LE_1RF0RF_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE0RE_1LF0LF_0LG1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_23 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1LA_1LF0RE_0LG1RF_1RE0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1RA_1RF0LE_0RG1LF_1LE0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6075_24 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LE_1RB1RC_0RD1LF_1LF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RE_1LB1LC_0LD1RF_1RF1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
