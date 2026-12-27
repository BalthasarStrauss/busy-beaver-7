(* CTL7D_6008.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6008) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RB0RB_0RE1RD_1LF0LE_1LG1LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LB0LB_0LE1LD_1RF0RE_1RG1RC_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6008_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1RB_1RC0LA_1RF0LF_1LG0RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LE1LB_1LC0RA_1LF0RF_1RG0LA_0LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0RB_0RE1RD_1LF0LE_1LG1LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF0LB_0LE1LD_1RF0RE_1RG1RC_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_03 : ~halts (TM_from_str "1RB---_1LC0RE_0RB0RD_1LG1LC_0RF1RE_1LD0LF_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LB0LD_1RG1RC_0LF1LE_1RD0RF_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LB0LA_1RD0RE_1RB0RG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_0RB0RA_1LD0LE_1LB0LG_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LA1LD_1RE0RB_1RA0LF_0LB0LE_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RA1RD_1LE0LB_1LA0RF_0RB0RE_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_06 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0RD_1RE1LB_1RF0LG_1RA0RE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0LD_1LE1RB_1LF0RG_1LA0LE_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_07 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_0RE1LD_1LB1LE_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_0LE1RD_1RB1RE_0LG0RC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_08 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_0LE0LC_1RC0LA_0RB1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF1RD_0RE0RC_1LC0RA_0LB1LG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6008_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF0LB_0RG1RB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF0RB_0LG1LB_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6008_10 : ~halts (TM_from_str "1RB---_1LC1RC_0LG0LD_1RE0LD_0RF0RB_0LB1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG0RD_1LE0RD_0LF0LB_0RB1LG_0LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LD_0RE0LE_1LB1LF_0RB0LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RD_0LE0RE_1RB1RF_0LB0RC_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_12 : ~halts (TM_from_str "1RB---_1RC---_1RD0RF_1LE0RC_1LD0RF_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1LD0LF_1RE0LC_1RD0LF_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_0RD1LE_1RF0LB_0LA0RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_0LD1RE_1LF0RB_0RA0LF_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_14 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_0LE1RA_0LF0LC_0RG1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_0RE1LA_0RF0RC_0LG1RF_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6008_15 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LB1LE_1LF0RF_0RC0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LG_1RB1RE_1RF0LF_0LC0RD_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6008_16 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LE1RE_0RA1LB_0LA0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LB_0RE1LE_0LA1RB_0RA0RG_0RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_17 : ~halts (TM_from_str "1RB---_1RC0RF_0LC1LD_1LE1RE_1LA0RE_1LF1LG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RC1RD_1RE1LE_1RA0LE_1RF1RG_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_18 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LC_0LB0LE_0LF1LD_1RF1RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RC_0RB0RE_0RF1RD_1LF1LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_19 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1LG_0RE0LB_1LF1RE_0LA1LD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD1RG_0LE0RB_1RF1LE_0RA1RD_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_20 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RB_1LF1RE_1LD0RE_0LE1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LB_1RF1LE_1RD0LE_0RE1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_21 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RB_1RC0LE_0RA0LF_1LB0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LB_1LC0RE_0LA0RF_1RB0RG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RG_0RA1LE_1LF0LD_1RG0LC_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LG_0LA1RE_1RF0RD_1LG0RC_0LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_23 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1LB_0LE0LG_1LD1LC_1LE0RF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD1RB_0RE0RG_1RD1RC_1RE0LF_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6008_24 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RC_0LE0RA_1LG1LF_0LB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LC_0RE0LA_1RG1RF_0RB0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
