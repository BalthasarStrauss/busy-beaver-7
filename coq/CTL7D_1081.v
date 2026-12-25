(* CTL7D_1081.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1081) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_00 : ~halts (TM_from_str "1RB0LA_1RC0RB_1LD1RB_1LE0LD_1LA1LF_0LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_1RD1LB_1RE0RD_1RA1RF_0RG0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1081_01 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RD_1RE1LA_0RF1RD_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LD_1LE1RA_0LF1LD_1LA0LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_02 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1LA_0LG0LC_0RF0RB_1RA1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1RA_0RG0RC_0LF0LB_1LA1RA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_03 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RA_1LE0LD_0LF0LE_1RF0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LA_1RE0RD_0RF0RE_1LF0LB_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1081_04 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD1LA_1LB1RE_---1RF_0RA0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_1LD1RA_1RB1LE_---1LF_0LA0LG_1LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_05 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0RE_0RA0LB_1RF0RA_1LD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0LE_0LA0RB_1LF0LA_1RD0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_06 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD---_1LE0RG_0LG0RB_1LE0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1LD---_1RE0LG_0RG0LB_1RE0LD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1081_07 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_1RB0RE_---1RF_0LB1RA_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_1LB0LE_---1LF_0RB1LA_1LG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_08 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1RD_0LE1LD_0RA1LF_1RD1LA_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---1LD_0RE1RD_0LA1RF_1LD1RA_0RD1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_09 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE1RE_0LA1LF_0LD1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE1LE_0RA1RF_0RD1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_10 : ~halts (TM_from_str "1RB0LB_1LB0LC_1RD0LG_0RE---_1RA0LF_1RC0LA_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB0RC_1LD0RG_0LE---_1LA0RF_1LC0RA_0RF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_11 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD1RC_1LB1RF_---1LA_1LG0RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD1LC_1RB1LF_---1RA_1RG0LG_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_12 : ~halts (TM_from_str "1RB0LB_1LC0LG_0RA0LD_1LE0RF_1RF1RD_0RB0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_0LA0RD_1RE0LF_1LF1LD_0LB0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1LA0LA_1RG1LF_0LE0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1RA0RA_1LG1RF_0RE0LD_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_0RE0LG_1LF0RF_1LA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_0LE0RG_1RF0LF_1RA0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE1LG_1LA0LE_1RB0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE1RG_1RA0RE_1LB0LC_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_16 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LF1RD_0RG1RE_1LB1RC_1RF0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RF1LD_0LG1LE_1RB1LC_1LF0LE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_17 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LA1RE_1RG1RF_0RD1RD_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RA_0RA1LE_1LG1LF_0LD1LD_0RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_18 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_1LE0LA_1LA1LG_0LF0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_1RE0RA_1RA1RG_0RF0LA_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_19 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_20 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0LE_0LA1LD_---0RA_0LG0RC_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0RE_0RA1RD_---0LA_0RG0LC_0LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_21 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RF_---1LE_1RC0RB_1RB0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LF_---1RE_1LC0LB_1LB0LG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_22 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RA_0RA0LE_0LD1LD_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LA_0LA0RE_0RD1RD_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1081_23 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RG_1RE0LE_1RF0LD_1RC---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LG_1LE0RE_1LF0RD_1LC---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1081_24 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RA_1RE0LA_1RF1LF_1LE1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0LA_1LE0RA_1LF1RF_1RE1RD_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
