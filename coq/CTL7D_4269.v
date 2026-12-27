(* CTL7D_4269.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4269) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1LB1LD_0RF0RG_0RA1RE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_1RB1RD_0LF0LG_0LA1LE_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4269_01 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RG_1RD0RF_0RE0LA_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_0RB0LG_1LD0LF_0LE0RA_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LE1LD_1LC0RC_1LF0LC_1RF0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE1RD_1RC0LC_1RF0RC_1LF0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_03 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RD_1RA1LB_0LF0LG_1RF0LC_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LD_1LA1RB_0RF0RG_1LF0RC_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_04 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0LE1LE_1LB0LF_1RG0RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0RE1RE_1RB0RF_1LG0LF_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RA0LE_1RB0LD_1RG1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LA0RE_1LB0RD_1LG1LA_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LD_1RE0RF_1LB1RA_1RA0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RD_1LE0LF_1RB1LA_1LA0RG_0RF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_1RF0LE_1RC1LE_---0RB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_1LF0RE_1LC1RE_---0LB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1LE0LD_0LF1LE_1RA0LG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1RE0RD_0RF1RE_1LA0RG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LD_1RB1LE_1LF0LB_1LC1LA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RD_1LB1RE_1RF0RB_1RC1RA_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF1LC_0RF0LC_1RA0LF_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RF1RC_0LF0RC_1LA0RF_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RD1LE_1RB0LF_1RA0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LD1RE_1LB0RF_1LA0RE_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1LE1RB_1LF0LE_1LC1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_1RE1LB_1RF0RE_1RC1RF_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_14 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LG0LF_0RC1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RG0RF_0LC1RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_15 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1RG_1LE0RG_1LF0LF_0LB0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1LG_1RE0LG_1RF0RF_0RB0RE_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_16 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RG_0LF0LE_1LD0LD_1RF0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LG_0RF0RE_1RD0RD_1LF0RC_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_17 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LD_1LE1RA_1RF0LE_1LG0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RD_1RE1LA_1LF0RE_1RG0LD_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_18 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RB_1LE1RA_1RF0LE_1LG0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LB_1RE1LA_1LF0RE_1RG0LD_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_19 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LB1LE_1LC0LE_1RA1RG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1RB1RE_1RC0RE_1LA1LG_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_20 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RD0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LD0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4269_21 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD0RA_1LE---_0LA1LF_0LG1LE_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD0LA_1RE---_0RA1RF_0RG1RE_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4269_22 : ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1RC_1LA1RE_0RD---_0LG0RG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0RD1LC_1RA1LE_0LD---_0RG0LG_1LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4269_23 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD1RF_1RE0LD_0LB0RG_1RC1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD1LF_1LE0RD_0RB0LG_1LC1LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4269_24 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_1RD0LC_0RE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA0LB_1LD0RC_0LE0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
