(* CTL7D_023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 23) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LB_0RE0LD_0LF0RA_1RG1LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RB_0LE0RD_0RF0LA_1LG1RD_1LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_01 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LB_1RA0RE_1RF0LE_0RG1RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RB_1LA0LE_1LF0RE_0LG1LD_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_02 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1RC1LF_0RF1RE_1RG0LB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1LC1RF_0LF1LE_1LG0RB_1LA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_03 : ~halts (TM_from_str "1RB---_1LC1LB_1RF1LD_0LE1RD_1RA0LG_1RE0RC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF1RD_0RE1LD_1LA0RG_1LE0LC_0LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_04 : ~halts (TM_from_str "1RB---_1LC1LB_1RF1RD_0RE0LD_1LA0RG_0RA1RE_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF1LD_0LE0RD_1RA0LG_0LA1LE_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_05 : ~halts (TM_from_str "1RB---_1LC1LB_1RF1RD_1RE0LD_1LB0RG_0RA0LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF1LD_1LE0RD_1RB0LG_0LA0RC_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LD1LC_1RA1RE_1RG0RF_1RA1RD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RD1RC_1LA1LE_1LG0LF_1LA1LD_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0RD_1RG0LE_1LB0RF_1LE1RC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0LD_1LG0RE_1RB0LF_1RE1LC_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_08 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LE0LC_1RF0RD_1RG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RE0RC_1LF0LD_1LG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_09 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LE0LC_1RF0RD_1RG0RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RE0RC_1LF0LD_1LG0LE_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_10 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_1LB0RF_0LB1RD_1RG0RE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RC_1RB0LF_0RB1LD_1LG0LE_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_11 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LD_1RA0LC_0LF1RF_0LC0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RD_1LA0RC_0RF1LF_0RC0LG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_12 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_0LE1RC_1RF1LC_1RD0RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_0RE1LC_1LF1RC_1LD0LA_0RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_13 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_1LE1RD_0RE1RF_1RA1RC_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_1RE1LD_0LE1LF_1LA1LC_0LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0LD_0LB1LG_1RF1LD_0RG0RF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0RD_0RB1RG_1LF1RD_0LG0LF_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_15 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0LD_1RE0RG_1RF0LF_0RB0LE_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0RD_1LE0LG_1LF0RF_0LB0RE_1RG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_16 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0RG_0LB0RF_0LE0RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0LG_0RB0LF_0RE0LD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_17 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0RG_1RB0RF_0LA0RD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0LG_1LB0LF_0RA0LD_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_18 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1LF_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1RF_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_19 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_0LE0RE_1RF0LF_1LG0RC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_0RE0LE_1LF0RF_1RG0LC_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_20 : ~halts (TM_from_str "1RB---_1LC1RD_0LA1RB_1LE0RC_0LB1LF_1LD0LG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA1LB_1RE0LC_0RB1RF_1RD0RG_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_21 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RB_1LE1RG_1LF0LD_0LA1LC_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE0LB_1RE1LG_1RF0RD_0RA1RC_0LD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_22 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_1RC0RF_1LD1LF_0RG0LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_1LC0LF_1RD1RF_0LG0RC_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_23 : ~halts (TM_from_str "1RB---_1LC1RD_1RC0RB_0LD0RE_1LF1RG_0LB0LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LC0LB_0RD0LE_1RF1LG_0RB0RF_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_023_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_1LF1RF_1RG0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD0LB_1RF1LF_1LG0RE_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
