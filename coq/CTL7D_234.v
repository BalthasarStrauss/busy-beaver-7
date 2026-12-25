(* CTL7D_234.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 234) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_00 : ~halts (TM_from_str "1RB0LA_1RC0RD_0RD0RF_0RE0RC_1LE1LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0LD0LF_0LE0LC_1RE1RF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_234_01 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD1RE_1LE1RB_1LF0RF_---1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD1LE_1RE1LB_1RF0LF_---1RG_1RA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_02 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RF_0RE0RB_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD0LF_0LE0LB_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_03 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RF_0RE0RC_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD0LF_0LE0LC_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_04 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_05 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_06 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0LD_1LA1LC_1RF1LE_---1RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0RD_1RA1RC_1LF1RE_---1LG_0LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_07 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0LE_1RE0LD_0LF0RG_0RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0RE_1LE0RD_0RF0LG_0LA0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_08 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1LA_0LG0LC_0RF0RB_1RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1RA_0RG0RC_0LF0LB_1LA1RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_234_09 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1LE_---0LC_1RF1LA_1RG1RA_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1RE_---0RC_1LF1RA_1LG1LA_1LC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_10 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---0RG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---0LG_0RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_234_11 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---0RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---0LG_0LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_12 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---0RG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---0LG_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_13 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RE_1LE1LD_1RB1RA_---1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LE_1RE1RD_1LB1LA_---1LG_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_14 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD---_1LE1LG_0LB1LF_0LD0RG_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD---_1RE1RG_0RB1RF_0RD0LG_0LG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_15 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD---_1LE1LG_0LB1LF_0LD0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD---_1RE1RG_0RB1RF_0RD0LG_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_16 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD0RF_0RE0RC_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD0LF_0LE0LC_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_17 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD0RG_1LD0LE_1LE1LA_1RE---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD0LG_1RD0RE_1RE1RA_1LE---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_18 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1LB_0RE0RB_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1RB_0LE0LB_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_19 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1LB_0RE0RB_1LE1LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1RB_0LE0LB_1RE1RF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_20 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RB_1LE0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LB_1RE0RF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_21 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RB_1LE1LF_0RG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LB_1RE1RF_0LG1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_22 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RB_1LE1LF_1RC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LB_1RE1RF_1LC1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_23 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RB_1LE1LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LB_1RE1RF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_24 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
