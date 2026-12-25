(* CTL7D_027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 27) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RG_0LF0LE_1RD1RE_1RA0LC_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LG_0RF0RE_1LD1LE_1LA0RC_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_01 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RA_1RE0LE_1LD0LF_0LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0LA_1LE0RE_1RD0RF_0RG1LF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RA_1LE0LB_0LF0LD_0RA0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LA_1RE0RB_0RF0RD_0LA0RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LB1LE_1RG0LC_1LC1RB_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RB1RE_1LG0RC_1RC1LB_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_04 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LF_1LD0RB_1LB0RA_0LC1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RF_1RD0LB_1RB0LA_0RC1RG_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_05 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RB_0LE0LG_1LB0RC_0LE1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LB_0RE0RG_1RB0LC_0RE1LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LB_1LF1LE_0LA1RF_0RG0LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RB_1RF1RE_0RA1LF_0LG0RF_0RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1RB0LC_1LC1LG_1RB0RA_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1LB0RC_1RC1RG_1LB0LA_1LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_1LA0LC_1LC0LB_1RG1LA_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RE_1RA0RC_1RC0RB_1LG1RA_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LG_1LE1LD_1LA0LD_0LF1RB_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RG_1RE1RD_1RA0RD_0RF1LB_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_10 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1RE0LE_1LD0LF_0LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1LE0RE_1RD0RF_0RG1LF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_11 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RE_1RE0LE_1LD0LF_0LG0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LE_1LE0RE_1RD0RF_0RG0LA_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_12 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RG_1RE0LE_1LD0LF_0LG0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LG_1LE0RE_1RD0RF_0RG0LA_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1RD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_14 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LB_1RE1RC_1RF1LG_1LE0RA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RB_1LE1LC_1LF1RG_1RE0LA_1LC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_15 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_1RE0LE_1LD0LF_0LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_1LE0RE_1RD0RF_0RG1LF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_1LF0LC_1LD0RA_1LG0RB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_1RF0RC_1RD0LA_1RG0LB_1LC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RF0LE_1LD0LD_0RB1RD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LF0RE_1RD0RD_0LB1LD_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_18 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0LE1RD_1LG0LF_1LD1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_0RE1LD_1RG0RF_1RD1RF_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LE0LE_1LB1LF_0LD1LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RE0RE_1RB1RF_0RD1RD_1RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_1RE0LD_1LF1RA_0RA0LF_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RB_1LE0RD_1RF1LA_0LA0RF_1LD1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1RE0LD_1LF1LB_0RA0LF_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1LE0RD_1RF1RB_0LA0RF_1LD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_22 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1RE0LD_1LF1RA_0RA0LF_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1LE0RD_1RF1LA_0LA0RF_1LD1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_027_23 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_0RA0LE_1LB1LF_1RF0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_0LA0RE_1RB1RF_1LF0RD_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_027_24 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_1RE0LE_1LC0RF_0LC0RC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_1LE0RE_1RC0LF_0RC0LC_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
