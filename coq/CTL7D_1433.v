(* CTL7D_1433.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1433) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1433_00 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD0RF_0LE0LD_0RF1LF_1RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1RD0LF_0RE0RD_0LF1RF_1LA0RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_01 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD0RG_0LE0LF_0RG1LA_0LD---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1RD0LG_0RE0RF_0LG1RA_0RD---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_02 : ~halts (TM_from_str "1RB1RC_0RC1LD_1RD0LD_1RE1RA_1LF1LG_0RD0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1LD0RD_1LE1LA_1RF1RG_0LD0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_03 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RB_1LB0LF_1RA0LG_---1LC_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LB_1RB0RF_1LA0RG_---1RC_0RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_04 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RB_1LB0LF_1RA0LG_---1LC_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LB_1RB0RF_1LA0RG_---1RC_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_05 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RC_0RA0LE_1LF1LG_0LD1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LC_0LA0RE_1RF1RG_0RD1LF_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_06 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD1RA_0RE0LG_---1LF_1LG0RC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD1LA_0LE0RG_---1RF_1RG0LC_1RB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_07 : ~halts (TM_from_str "1RB1RC_0RC1LF_0RD---_0RE0LG_1RF1RA_1LD0RG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_0LD---_0LE0RG_1LF1LA_1RD0LG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_08 : ~halts (TM_from_str "1RB1RC_0RC1LF_0RD1LC_1LE0LA_1LA0LF_---1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_0LD1RC_1RE0RA_1RA0RF_---1RG_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_09 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_1LB0LA_---0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_1RB0RA_---0RG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_10 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_1LB0LA_---0LG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_1RB0RA_---0RG_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_11 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_1LB0LA_0LG0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_1RB0RA_0RG0LB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_12 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_1LB0LA_1LG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_1RB0RA_1RG0LB_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_13 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_1LB0LA_1RA0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_1RB0RA_1LA0RG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_14 : ~halts (TM_from_str "1RB1RC_0RC1LG_0LD1RB_1RE0LB_1LF1LF_1LA1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_0RD1LB_1LE0RB_1RF1RF_1RA1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_15 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RE_0RE0LC_1LB1LF_1LE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_1RD1LE_0LE0RC_1RB1RF_1RE0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_16 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RE_1LE0LC_1LB1LF_1LE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_1RD1LE_1RE0RC_1RB1RF_1RE0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_17 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0LG_0LE0RC_1LF0LC_1RG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0RG_0RE0LC_1RF0RC_1LG---_0LA1RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1433_18 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0RD_1RC1LE_1RB1LF_0LB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0LD_1LC1RE_1LB1RF_0RB1RG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_19 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0RF_1RA0LE_0LD0LA_1RC0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0LF_1LA0RE_0RD0RA_1LC0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_20 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1LG_0LE0LD_1RA0LF_1LD0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD1RG_0RE0RD_1LA0RF_1RD0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_21 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1LG_0LE0RF_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD1RG_0RE0LF_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_22 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RG_1LE---_1LG1LF_1RG0LE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD1LG_1RE---_1RG1RF_1LG0RE_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1433_23 : ~halts (TM_from_str "1RB1RC_0RC1RA_1RD0RF_1RE0LD_1RF---_0LG1LF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1LD0LF_1LE0RD_1LF---_0RG1RF_0LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1433_24 : ~halts (TM_from_str "1RB1RC_0RC1RB_0RD1RE_1LD1LA_---1LF_1LC0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_0LD1LE_1RD1RA_---1RF_1RC0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
