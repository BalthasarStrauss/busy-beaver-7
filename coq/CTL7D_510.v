(* CTL7D_510.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 510) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0LC_1LA1LE_---0LF_1RG0LD_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0RC_1RA1RE_---0RF_1LG0RD_1RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_510_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---0LE_0LC1LF_1RC0LF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---0RE_0RC1RF_1LC0RF_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---1LE_1RE1LF_0RB1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---1RE_1LE1RF_0LB1RD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_---0LE_0LA0LF_1LA1LE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LB_---0RE_0RA0RF_1RA1RE_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_04 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_0LB1LE_---0LA_0RC0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LF_0RB1RE_---0RA_0LC0RA_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RG_1LF1LE_1LD1LC_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LG_1RF1RE_1RD1RC_1LB0RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LC_0LG1LE_---0RF_0RA0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1RC_0RG1RE_---0LF_0LA0RC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---0LE_0RF1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---0RE_0LF1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_08 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_09 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LB1LE_---0LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RB1RE_---0RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_10 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG1RE_---1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_11 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RG0LE_---1LF_0LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LG0RE_---1RF_0RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_12 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RF_1LA1LE_---0LC_1LG1RF_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LF_1RA1RE_---0RC_1RG1LF_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_510_13 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD1RE_1LA1LE_1LF0LD_1LD0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD1LE_1RA1RE_1RF0RD_1RD0LB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_14 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LA_0LF1LE_1RB0RF_0RA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RA_0RF1RE_1LB0LF_0LA0RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LA_0LF1LE_1RB0RF_0RE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RA_0RF1RE_1LB0LF_0LE0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_16 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_---0LE_0LC1LF_0LA1LC_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_---0RE_0RC1RF_0RA1RC_1RC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_17 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0RG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0LG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_18 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RE_---0LC_0LF0RA_1LA0RD_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LE_---0RC_0RF0LA_1RA0LD_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_19 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LE_0RE0LC_1LA0RF_---1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RE_0LE0RC_1RA0LF_---1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LE_0RE0LC_1LA0RF_---1RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RE_0LE0RC_1RA0LF_---1LG_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE1LE_0LA0LF_---0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE1RE_0RA0RF_---0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE1LE_0LA1LF_---0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE1RE_0RA1RF_---0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_510_23 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RF_0LE0RD_0LA1LE_0RB0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LF_0RE0LD_0RA1RE_0LB0LE_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_510_24 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_1LF0RE_1LF1RB_1LA1LB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD---_1RF0LE_1RF1LB_1RA1RB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
