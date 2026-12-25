(* CTL7D_764.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 764) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_00 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RA_0RF0LE_1RD0LD_0LC0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RA1LA_0LF0RE_1LD0RD_0RC0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_01 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE0RF_1LC1LB_0LA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE0LF_1RC1RB_0RA1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_02 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE0RF_1LC1LB_0LA1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE0LF_1RC1RB_0RA1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_03 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE1RF_1LC1LB_0RC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE1LF_1RC1RB_0LC0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_04 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LE_1RE1RF_1LC1LF_0RC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RE_1LE1LF_1RC1RF_0LC0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_05 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LC1LD_1RE1RF_1RA0LE_0RE1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RC1RD_1LE1LF_1LA0RE_0LE1RB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_06 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LC1RD_0RB1LE_---0LF_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RC1LD_0LB1RE_---0RF_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_07 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0LB_1RC1RA_1RF1LB_---0RD_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0RB_1LC1LA_1LF1RB_---0LD_0RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_08 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0RA_1LB1LF_0LD0LE_1LG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD0LA_1RB1RF_0RD0RE_1RG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_764_09 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RA_1LB0LD_1LD1LF_1RE1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD1LA_1RB0RD_1RD1RF_1LE1LF_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_0RD1RC_1RE0LE_1LD0LF_0LD1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_0LD1LC_1LE0RE_1RD0RF_0RD1LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD0RB_1LE0LG_1LF1LE_1RC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD0LB_1RE0RG_1RF1RE_1LC0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_12 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_1LE0LE_1RB0LD_---1LB_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD1LA_1RE0RE_1LB0RD_---1RB_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RF_0LE0LD_1LG1LF_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD1LF_0RE0RD_1RG1RF_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_14 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LE_1RE1RB_1LC1LB_---0RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0RE_1LE1LB_1RC1RB_---0LG_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_15 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LE_1RE1RB_1LC1LB_---0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0RE_1LE1LB_1RC1RB_---0LG_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_16 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LE_1RE1RB_1LC1LB_---0RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0RE_1LE1LB_1RC1RB_---0LG_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_17 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LE_1RE1RB_1LC1LB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD0RE_1LE1LB_1RC1RB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_18 : ~halts (TM_from_str "1RB0RG_0RC1LG_1RD0LE_1RE0LF_1LC1LB_---1RA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_1LD0RE_1LE0RF_1RC1RB_---1LA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_19 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RB_1LE---_0LG0LF_1LA0LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1LB_1RE---_0RG0RF_1RA0RG_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_20 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_21 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_22 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RE_1RE1LA_1RF1LE_---0LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0LE_1LE1RA_1LF1RE_---0RD_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_23 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_764_24 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RF_1LE1LA_1RF1LE_---0LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LF_1RE1RA_1LF1RE_---0RD_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
