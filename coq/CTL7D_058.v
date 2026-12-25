(* CTL7D_058.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 58) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_00 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1LD_1LE1RD_0LG0LF_0LE0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD1RD_1RE1LD_0RG0RF_0RE0LA_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RB_1LF1LE_0LA0LD_1RF1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LB_1RF1RE_0RA0RD_1LF1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RF_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LF_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0LE1LD_0RA0LE_1RE0RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0RE1RD_0LA0RE_1LE0LG_0LD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_04 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LF_1LE0RG_1LC0LG_1LD0LD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RF_1RE0LG_1RC0RG_1RD0RD_0LB1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_05 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RG0LE_1LB1LF_1RF0LD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LG0RE_1RB1RF_1LF0RD_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_07 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RB_0LD0RE_1LF1RA_0LG1LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LB_0RD0LE_1RF1LA_0RG1RC_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_08 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RF_1RE0LE_1LD0LF_1LG0RA_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LF_1LE0RE_1RD0RF_1RG0LA_0LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_09 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_10 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_1LF0LE_0LG1LD_1RG0LA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LF_1RF0RE_0RG1RD_1LG0RA_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_11 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RB_0RE0RA_1LF1RD_0LB0LE_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LB_0LE0LA_1RF1LD_0RB0RE_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_12 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RG_0LE0LE_1LF1RC_1LA1LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LG_0RE0RE_1RF1LC_1RA1RC_1LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LF1LE_0RG0LD_0RG1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RF1RE_0LG0RD_0LG1LA_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_14 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_0LE0RG_0LF1LE_0RB1LD_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_0RE0LG_0RF1RE_0LB1RD_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_15 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_16 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RA_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LA_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_17 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RF_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LF_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RA_1LF1LE_1LG0LD_0RB0LD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LA_1RF1RE_1RG0RD_0LB0RD_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_19 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LB_1LE0RG_0LF1LE_1RA0LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RB_1RE0LG_0RF1RE_1LA0RF_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_20 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RE1LA_0RE0RD_1LF0RB_0LG---_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_0LE1RA_0LE0LD_1RF0LB_0RG---_1LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_21 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD0RD_1RE1LF_1LD---_1RB0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD0LD_1LE1RF_1RD---_1LB0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_22 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RF_1LE0LG_0LA1LD_1LD0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD1LF_1RE0RG_0RA1RD_1RD0LB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_23 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RF_1LE0LG_0LA1LD_1LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD1LF_1RE0RG_0RA1RD_1RD0LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_058_24 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
