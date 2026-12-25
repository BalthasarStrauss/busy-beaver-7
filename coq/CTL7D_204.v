(* CTL7D_204.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 204) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_00 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RE_1LE0LC_1LB0RF_1RC0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LE_1RE0RC_1RB0LF_1LC0LG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0LE_1RF0LE_1LD0LB_0RG0RA_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0RE_1LF0RE_1RD0RB_0LG0LA_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RA_0LE1LD_0RF1LG_0LG0RB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LA_0RE1RD_0LF1RG_0RG0LB_1LE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RA_1RF1LE_0LF0LE_0RG0LB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LA_1LF1RE_0RF0RE_0LG0RB_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RA_1RF1LE_0LF0LE_0RG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LA_1LF1RE_0RF0RE_0LG0RG_1LC0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RA_1RF1LE_0RF1LE_0RG0LC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LA_1LF1RE_0LF1RE_0LG0RC_0RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_0LG0LE_1LB0RA_1RC0LA_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_0RG0RE_1RB0LA_1LC0RA_1RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_1RE0LB_0RF0RE_1RG1RD_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_1LE0RB_0LF0LE_1LG1LD_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_1RE0LB_0RF0RE_1RG1RD_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_1LE0RB_0LF0LE_1LG1LD_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RD_0RA0LE_1LF0LG_1LC0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LD_0LA0RE_1RF0RG_1RC0RF_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_0LD1LE_0LA0LG_0RF1RC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_0RD1RE_0RA0RG_0LF1LC_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_204_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_1RF1LE_1LD0LB_1LC1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_1LF1RE_1RD0RB_1RC1RE_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_204_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_1RF1LE_1LF0LB_1LC1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_1LF1RE_1RF0RB_1RC1RE_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RA_1RG1LE_0RB0RF_0RC0LC_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LA_1LG1RE_0LB0LF_0LC0RC_1LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RG0LE_1RF1LB_0RD---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1LG0RE_1LF1RB_0LD---_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_0LE1LB_0RB0LF_1RA0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LE_0RE1RB_0LB0RF_1LA0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_204_16 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LD0LE_1LA1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RD0RE_1RA1RF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_204_17 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RF_1LB0LE_1LD0RE_1RG0RD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LF_1RB0RE_1RD0LE_1LG0LD_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_204_18 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RF_1LE0LG_1LB1LE_1RA0RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LF_1RE0RG_1RB1RE_1LA0LB_1LF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_19 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_1LB1LE_0RB1LF_1RE0LA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_1RB1RE_0LB1RF_1LE0RA_0RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_20 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RA_1RE1LD_1LF0RE_0LF0LG_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD1LA_1LE1RD_1RF0LE_0RF0RG_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_21 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LB_1RE0LC_1LF1RC_0RA1LG_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RB_1LE0RC_1RF1LC_0LA1RG_0RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_204_22 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LF_1LA0RF_0RB1LE_1RG1LF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RF_1RA0LF_0LB1RE_1LG1RF_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_23 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LF_1RE1RG_1LC0RE_1LB1LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RF_1LE1LG_1RC0LE_1RB1RE_0LB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_204_24 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RC_1RE1RC_0LF1LG_1LB0LF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LC_1LE1LC_0RF1RG_1RB0RF_1RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
