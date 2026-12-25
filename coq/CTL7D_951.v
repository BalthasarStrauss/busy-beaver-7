(* CTL7D_951.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 951) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_951_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0RC_1RB0RF_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0LC_1LB0LF_0LA1LF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_1LA0RA_0LD1RF_---1RC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_1RA0LA_0RD1LF_---1LC_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_951_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LA_1RE1LD_0RF0LC_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RA_1LE1RD_0LF0RC_---1LG_0LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0RE1LF_1RB1LE_---0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0LE1RF_1LB1RE_---0RG_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RC1RB_1RF0RA_1LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LC1LB_1LF0LA_1RG0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RE1LE_1LC1RF_1RG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LE1RE_1RC1LF_1LG1LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RE1RB_1LC1RF_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LE1LB_1RC1LF_1LG0RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RE1RB_1LC1RF_1RG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LE1LB_1RC1LF_1LG1LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RF1RB_1LC1RD_---0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LF1LB_1RC1LD_---0LG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LD1RB_1LC1RF_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RD1LB_1RC1LF_1LG0RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LE0LB_0LC1RF_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RE0RB_0RC1LF_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LF1RB_1LC1RF_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RF1LB_1RC1LF_1LG0RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LF1RB_1LC1RF_1RG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RF1LB_1RC1LF_1LG1LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RF1RB_1LC1RD_---1RG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LF1LB_1RC1LD_---1LG_0LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RF1RB_1LC1RD_---1RG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LF1LB_1RC1LD_---1LG_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_15 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_1LG0LB_1RC0LC_---0RD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_1RG0RB_1LC0RC_---0LD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_16 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_1RE0LD_1LF1RE_1RG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_1LE0RD_1RF1LE_1LG1RA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_17 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LA_---0LC_1RF1RD_0RA1RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RA_---0RC_1LF1LD_0LA1LG_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_18 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LA_---0LC_1RF1RD_0RA1RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RA_---0RC_1LF1LD_0LA1LG_1LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_19 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LE_1LF1LB_---0RF_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RE_1RF1RB_---0LF_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LF_1LG0LB_1RC0LC_---0LE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RF_1RG0RB_1LC0RC_---0RE_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_21 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LA_1RE0LC_0RD1RF_1RG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RA_1LE0RC_0LD1LF_1LG1LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_22 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RE_1LE0RD_0LB0RA_0RC0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0LE_1RE0LD_0RB0LA_0LC0LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_23 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1LB_1RE0LC_1RA---_1LC1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1RB_1LE0RC_1LA---_1RC1LG_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_951_24 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1LF_1LE0RD_0LB0RA_0RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1RF_1RE0LD_0RB0LA_0LG0RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
