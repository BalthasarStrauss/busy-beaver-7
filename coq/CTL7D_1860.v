(* CTL7D_1860.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1860) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_00 : ~halts (TM_from_str "1RB---_0LC0LF_1LD0RD_1RE0RG_1LB1RA_0LG1LC_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RD0LD_1LE0LG_1RB1LA_0RG1RC_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_01 : ~halts (TM_from_str "1RB---_0LC0RC_0RA1RD_1LE0RF_1LF1LE_1RB0LG_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LA1LD_1RE0LF_1RF1RE_1LB0RG_0RE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_1LC1RE_1LF0LB_1LG0RC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RE0LD_1RC1LE_1RF0RB_1RG0LC_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1860_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1RE0LB_1RB0RF_0RE1RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1LE0RB_1LB0LF_0LE1LA_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_04 : ~halts (TM_from_str "1RB---_0LC1LB_0LD1LC_1RE0LB_1LF1RG_0RE1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RD1RC_1LE0RB_1RF1LG_0LE1LF_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_05 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LC_0RG1LE_1RA0LF_0RB0LD_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RC_0LG1RE_1LA0RF_0LB0RD_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_06 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0LF_1RE1LE_1RF0LD_1LD1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0RF_1LE1RE_1LF0RD_1RD1LG_0LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1860_07 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1RE_1LB1LG_0RF1RA_1LC0RB_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD1LE_1RB1RG_0LF1LA_1RC0LB_0RB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_08 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA1RG_1LF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_09 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LB0RA_0LF0LB_1RG1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RB0LA_0RF0RB_1LG1RG_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_10 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RA_1RE0LF_0RB1RC_1RD0LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LA_1LE0RF_0LB1LC_1LD0RG_1LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0RE0RC_1LF0RA_1LB0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_0LE0LC_1RF0LA_1RB0RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1860_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1RE0LD_1LB0RA_0LB1LC_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LG_1LE0RD_1RB0LA_0RB1RC_0RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0LE---_1LA1LF_1RG0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_0RE---_1RA1RF_1LG0RG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1860_14 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RA_1LE0LF_0LF0LD_1RB1LG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LA_1RE0RF_0RF0RD_1LB1RG_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_15 : ~halts (TM_from_str "1RB---_0RC0RD_0LC1LD_1RE0LF_1RA0RE_1LB0LG_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RC1RD_1LE0RF_1LA0LE_1RB0RG_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1860_16 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LF_1RE1LG_1LC0RF_0RG1LB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RD1RF_1LE1RG_1RC0LF_0LG1RB_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1860_17 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1RE1LG_1LF1RG_1RB1LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LB_1LE1RG_1RF1LG_1LB1RE_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_18 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RD_1LE0LE_1LA1LF_0LE0LG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LD_1RE0RE_1RA1RF_0RE0RG_1LB0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_19 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RG_0RB1LE_1LF0LE_0LA1LG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LG_0LB1RE_1RF0RE_0RA1RG_0LC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_20 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0LG_1LA1RB_1LF1RD_1LC1LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0RG_1RA1LB_1RF1LD_1RC1RF_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_21 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RG_1LD0LE_1LF1LC_0RF0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LG_1RD0RE_1RF1RC_0LF0RG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_22 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RC_0LE0LF_1RC0LB_1RG0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LC_0RE0RF_1LC0RB_1LG0RF_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_23 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_0RE1RA_1LF1LA_1LC0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_0LE1LA_1RF1RA_1RC0RC_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1860_24 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_0RE0RA_0RF1RD_1LB1RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_0LE0LA_0LF1LD_1RB1LG_1LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
