(* CTL7D_214.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 214) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_00 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LF_1RE0LE_1LD0LF_0LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RF_1LE0RE_1RD0RF_0RG1LF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_01 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_02 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_03 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1LD_0LF1LE_0RC1LB_1RA0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RC1RD_0RF1RE_0LC1RB_1LA0RC_0LE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_0LF0LC_1LC0RA_0RA0LB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_0RF0RC_1RC0LA_0LA0RB_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_0LF0LC_1LC0RD_0RA0LB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_0RF0RC_1RC0LD_0LA0RB_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_0LF0LC_1LD0RA_0RA1LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_0RF0RC_1RD0LA_0LA1RE_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_0RF0LC_1LC0RA_1LC1RE_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_0LF0RC_1RC0LA_1RC1LE_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RB1LE_1LC0LF_0LD1RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LB1RE_1RC0RF_0RD1LA_0LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_0LE0LE_1RA0LF_0LC0LG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_0RE0RE_1LA0RF_0RC0RG_0LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_0RE1LD_0LF0LE_0RG0LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_0LE1RD_0RF0RE_0LG0RC_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_1RF0LE_0LD1LD_1RA0RB_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_1LF0RE_0RD1RD_1LA0LB_0LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LE_0LG1LC_0LF0RB_0RA0LC_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RE_0RG1RC_0RF0LB_0LA0RC_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RA0LE_1LB1LF_1RF0LD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LA0RE_1RB1RF_1LF0RD_0RD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RA0LE_1LB1LF_1RF0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LA0RE_1RB1RF_1LF0RD_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RA0LE_1LB1LF_1RF0LD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LA0RE_1RB1RF_1LF0RD_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RA0LE_1LB1LF_1RF0LD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LA0RE_1RB1RF_1LF0RD_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_18 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RG0LE_1LB1LF_1RF0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LG0RE_1RB1RF_1LF0RD_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1RE0LD_1LF1LF_0RA0LF_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1LE0RD_1RF1RF_0LA0RF_1LD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1RE0LD_1LF1RA_0RA0LF_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1LE0RD_1RF1LA_0LA0RF_1LD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LF0LC_1LE0LB_1LA0LB_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RF0RC_1RE0RB_1RA0RB_1LB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_22 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LF0LC_1LF0LB_1LA0LB_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RF0RC_1RF0RB_1RA0RB_1LB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_23 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1RF0LE_1LD0LD_0RB1RD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1LF0RE_1RD0RD_0LB1LD_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_214_24 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_0RG0LE_1LB1LF_1RF0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_0LG0RE_1RB1RF_1LF0RD_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
