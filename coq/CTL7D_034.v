(* CTL7D_034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 34) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_00 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD0RF_0RE0RB_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD0LF_0LE0LB_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_01 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RB_1LE0LF_0RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LB_1RE0RF_0LG1LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_02 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE1RG_1LE1LF_1RC1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE1LG_1RE1RF_1LC1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_04 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_0RG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_0LG1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_05 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_1RC1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_1LC1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_06 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_1RC1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_1LC1RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_07 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_1RG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_1LG1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_08 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD---_0RB1LE_1RA0LF_1RD0LB_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD---_0LB1RE_1LA0RF_1LD0RB_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_034_09 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0LA_0LE1LB_0LF1LE_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0RA_0RE1RB_0RF1RE_0LA1LF_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_10 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD1RE_1LB1LD_0LG1RF_0RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD1LE_1RB1RD_0RG1LF_0LA0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_11 : ~halts (TM_from_str "1RB0LA_1RC1LC_0RD1RF_0RE1RD_1LE1LA_1RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_0LD1LF_0LE1LD_1RE1RA_1LG0RF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_12 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD1RF_1RC1LE_1LB0LD_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD1LF_1LC1RE_1RB0RD_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_13 : ~halts (TM_from_str "1RB0LA_1RC1RC_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_14 : ~halts (TM_from_str "1RB0LA_1RC1RC_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_15 : ~halts (TM_from_str "1RB0LA_1RC1RC_1LD1RF_1RF1LE_1LB0LD_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_1RD1LF_1LF1RE_1RB0RD_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_16 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RE_---0LE_1LA1LF_0RB0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LE_---0RE_1RA1RF_0LB0RG_1RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_17 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RE_---0LE_1LA1LF_0RB0LG_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LE_---0RE_1RA1RF_0LB0RG_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_18 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD0LG_0LE1RA_0LF---_1LC0RE_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD0RG_0RE1LA_0RF---_1RC0LE_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_19 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RE_1RB0LC_0RF---_0RB0LG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LE_1LB0RC_0LF---_0LB0RG_1RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_20 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0RF_1LE---_0LA1LE_1RE0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0LF_1RE---_0RA1RE_1LE0LG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_21 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1LB_0RE0RB_1LE1LF_1RC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1RB_0LE0LB_1RE1RF_1LC1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_22 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1LB_0RE0RB_1LE1LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1RB_0LE0LB_1RE1RF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_23 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RA_0RE0RB_1LE1LF_1RC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LA_0LE0LB_1RE1RF_1LC1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_034_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RA_0LE0LD_0RF1LE_1RF0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LA_0RE0RD_0LF1RE_1LF0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
