(* CTL7D_299.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 299) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_299_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RE1LD_1LB0LF_0RD1RE_1LG1LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE1RD_1RB0RF_0LD1LE_1RG1RC_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_01 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RG0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LG0RF_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LC_0LE0LF_1LA1RF_1RG0RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RC_0RE0RF_1RA1LF_1LG0LB_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1LD_0RB0LD_1RF0LF_0RB0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE1RD_0LB0RD_1LF0RF_0LB0RG_1RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LE0LA_1RB1RF_0RB0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG0RD_1RE0RA_1LB1LF_0LB0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LD_0LE0LG_1RF0LC_0RB1RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LD0RD_0RE0RG_1LF0RC_0LB1LA_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1RF_0RD0RE_0LG0LF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1LF_0LD0LE_0RG0RF_1LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RD1LE_---0LF_0RG1RA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_1LD1RE_---0RF_0LG1LA_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE1RG_1RF0LC_0RA1RB_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE1LG_1LF0RC_0LA1LB_1RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0LG_0LF0LC_0RA0LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0RG_0RF0RC_0LA0RF_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RG0LD_1RE0LC_0LE1RA_1RG1RD_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG0RD_1LE0RC_0RE1LA_1LG1LD_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0LD_1LE1RB_1LC0LE_1RD0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RA0RD_1RE1LB_1RC0RE_1LD0LG_1RF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LA_0RA1RB_1LB0RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0RE0RA_0LA1LB_1RB0LG_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_1RE0LC_1RB0RD_1RG0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_1LE0RC_1LB0LD_1LG0LA_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RC1LA_0LG1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LC1RA_0RG1LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_299_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RG1LA_0LG1RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LG1RA_0RG1LB_1LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_16 : ~halts (TM_from_str "1RB---_1LC0RG_0RF1LD_1RE0LG_1RB0RF_0RA0LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LF1RD_1LE0RG_1LB0LF_0LA0RD_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LC1LC_1RF0LA_0RG1RF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RC1RC_1LF0RA_0LG1LF_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_18 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_1LE0RD_1RC0LE_0LG0LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_1RE0LD_1LC0RE_0RG0RF_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_19 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD0RE_1LA0RF_1RG1LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD0LE_1RA0LF_1LG1RD_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_20 : ~halts (TM_from_str "1RB---_1LC1LB_1LE0RD_0RA1RE_1RF0LE_1LB1LG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1RE0LD_0LA1LE_1LF0RE_1RB1RG_1LD1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1LC0LD_1RA1RF_0RG1RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1RC0RD_1LA1LF_0LG1LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_22 : ~halts (TM_from_str "1RB---_1LC1LC_0LD1LB_1RE0LC_0RD1RF_0LG0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0RD1RB_1LE0RC_0LD1LF_0RG0LG_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_299_23 : ~halts (TM_from_str "1RB---_1LC1LC_0LG0LD_1RD1RE_1RF0RG_1LB1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0RG0RD_1LD1LE_1LF0LG_1RB1RG_0LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_24 : ~halts (TM_from_str "1RB---_1LC1LD_0LG1LA_0RF0RE_1RF1LF_1LB0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RG1RA_0LF0LE_1LF1RF_1RB0LG_1LD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
