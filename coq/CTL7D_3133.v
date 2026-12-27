(* CTL7D_3133.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3133) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_00 : ~halts (TM_from_str "1RB1RA_1LC1RG_---1RD_0RC0LE_1RG1LF_1RA1LD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_---1LD_0LC0RE_1LG1RF_1LA1RD_1RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_01 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0LE_1RE0RC_1LF0LA_0LG0LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD0RE_1LE0LC_1RF0RA_0RG0RF_1RC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_1RC1LE_1LA0LE_1LA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_1LC1RE_1RA0RE_1RA1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_03 : ~halts (TM_from_str "1RB1RA_1RC1LG_0RD1RF_1LE0LD_1LF0RF_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_0LD1LF_1RE0RD_1RF0LF_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_04 : ~halts (TM_from_str "1RB1RB_0RC0RC_1RD1RA_1LE---_0RG1LF_0LG1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LC_1LD1LA_1RE---_0LG1RF_0RG1RA_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3133_05 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD0LB_1LE0LC_1LF1LD_1LA---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1RD0RB_1RE0RC_1RF1RD_1RA---_0LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_06 : ~halts (TM_from_str "1RB1RB_1LB1LC_0RD0LA_0RB1RE_---1RF_1RD0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RB1RC_0LD0RA_0LB1LE_---1LF_1LD0RG_0RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_07 : ~halts (TM_from_str "1RB1RB_1LC0LC_1RD1LB_1LA1RE_0RG1LF_0RD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_1LD1RB_1RA1LE_0LG1RF_0LD1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_08 : ~halts (TM_from_str "1RB1RB_1LC0LF_1RD0LB_1RE0RC_0LA0RC_1LG1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_1LD0RB_1LE0LC_0RA0LC_1RG1RE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_09 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_0RE0LB_1RA1LF_1RF0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD1RC_0LE0RB_1LA1RF_1LF0LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_10 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE1LD_0LC0LA_1RA1RF_0RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LE1RD_0RC0RA_1LA1LF_0LG1LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_11 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LG_0RA1LF_1RG0LB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RG_0LA1RF_1LG0RB_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_12 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RG1LD_1LE0LC_0RA1LF_1RC0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1LG1RD_1RE0RC_0LA1RF_1LC0RB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3133_13 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LC_1LF1LE_1RC0LE_0RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1RC_1RF1RE_1LC0RE_0LA1LF_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_14 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0LC_---1LE_1LF1LE_1RA0LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0RC_---1RE_1RF1RE_1LA0RF_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_15 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LG_0LF0RA_1LD1LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RG_0RF0LA_1RD1RF_0RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_16 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_1RE0LG_1RF0RA_1LD1LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LG0LD_1LE0RG_1LF0LA_1RD1RF_0RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_17 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1LD_1RE0RF_0LC1LF_1LC1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LG1RD_1LE0LF_0RC1RF_1RC1RE_0LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_18 : ~halts (TM_from_str "1RB1RC_0LC1LG_0RF0RD_1LE0RA_1RA0LB_1LD---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RG_0LF0LD_1RE0LA_1LA0RB_1RD---_1RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_19 : ~halts (TM_from_str "1RB1RC_0LC1RE_1LB1RD_1RC0RA_0LF1LE_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_1RB1LD_1LC0LA_0RF1RE_0LD0RG_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_20 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD0LG_1LE1RE_1RB0LF_1LE0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_1RD0RG_1RE1LE_1LB0RF_1RE0RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_21 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD1LG_1LE1RB_1LA0LF_1LC---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LC_1LD1RG_1RE1LB_1RA0RF_1RC---_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_22 : ~halts (TM_from_str "1RB1RC_0RC1LF_0RD1LC_1LE0LA_1LA0LF_---1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_0LD1RC_1RE0RA_1RA0RF_---1RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_23 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RF1LD_---0LE_0RB0LC_1LG1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LF1RD_---0RE_0LB0RC_1RG1RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3133_24 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RC0LC_0RA1LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LC0RC_0LA1RG_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
