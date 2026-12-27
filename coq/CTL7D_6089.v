(* CTL7D_6089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6089) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RF1LE_0LG1LC_0RA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LF1RE_0RG1RC_0LA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LC_---0LE_0RA1LE_0LG1LD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RC_---0RE_0LA1RE_0RG1RD_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_02 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD---_1LE1RD_0LG0RB_0RD0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD---_1RE1LD_0RG0LB_0LD0LC_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_03 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RG_1LE---_0LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LG_1RE---_0RA1RF_0RG0RD_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_04 : ~halts (TM_from_str "1RB0LG_0RC0LB_0LD0RF_0RE1LC_1RC---_0LA1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_0RD0LF_0LE1RC_1LC---_0RA1LG_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LE_0LE0RE_0LF0LC_0RF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RE_0RE0LE_0RF0RC_0LF0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_06 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RF_1LD0RE_---0RC_1RC0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LF_1RD0LE_---0LC_1LC0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD---_1LD0LE_1RF1LA_0RB1RE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD---_1RD0RE_1LF1RA_0LB1LE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_08 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD1LA_1LB1RD_0LF0LB_0LA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD1RA_1RB1LD_0RF0RB_0RA---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF0LC_0RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF0RC_0LG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1LG_0LE---_0RG1LF_0LA0LD_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1RG_0RE---_0LG1RF_0RA0RD_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE---_0RG1LF_0LA0LD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LB_0RE---_0LG1RF_0RA0RD_0LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RC_0LE0LF_0RA0LC_1LA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LC_0RE0RF_0LA0RC_1RA1LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_13 : ~halts (TM_from_str "1RB0LG_0RC1RG_0LD0LF_1LE---_0LA1LF_1RA0LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0RD0RF_1RE---_0RA1RF_1LA0RE_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RF1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0LF1LB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_15 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LC1RD_0RE0RD_1LA---_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RC1LD_0LE0LD_1RA---_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_16 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RB0LD_0RC1LE_0LF0LA_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LB0RD_0LC1RE_0RF0RA_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_17 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1LA0LE_1RA0RF_0RD0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1RA0RE_1LA0LF_0LD0LB_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_18 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1LD_1LE1LB_0LC---_1RB0RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1RD_1RE1RB_0RC---_1LB0LG_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_19 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RD_1LF0LE_1RC0LC_1LB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LD_1RF0RE_1LC0RC_1RB1RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6089_20 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD0RD_0RB1LE_0LE0LF_1RD0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD0LD_0LB1RE_0RE0RF_1LD0RA_1RF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD1LC_1RE0LC_1RF1RD_1LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0LD1RC_1LE0RC_1LF1LD_1RA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RB_1RG0LE_0RG1LF_1LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1LB_1LG0RE_0LG1RF_1RA0RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_23 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LC_1RE1LC_1RA0RA_---0LE_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RC_1LE1RC_1LA0LA_---0RE_1LE0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6089_24 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1LA_1LE1RC_0LF0LE_0RB1LG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD1RA_1RE1LC_0RF0RE_0LB1RG_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
