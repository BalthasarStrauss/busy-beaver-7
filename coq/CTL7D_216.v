(* CTL7D_216.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 216) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_00 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_1LE0RB_1LE1LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_1RE0LB_1RE1RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_216_01 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RF_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LF_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_216_02 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RF_1RE0LE_1LD0LF_1LG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD1LF_1LE0RE_1RD0RF_1RG0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_03 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_1RA0LE_1LF1LC_0LD0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_1LA0RE_1RF1RC_0RD0LF_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_04 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0RG0LE_0RC0LF_0LE1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0LG0RE_0LC0RF_0RE1RG_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_216_06 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RD_1LA0RB_0LA1LF_1RC1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LD_1RA0LB_0RA1RF_1LC1RG_0RC0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_07 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RF_1LE0RG_0LF1LC_0RA0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LF_1RE0LG_0RF1RC_0LA0RG_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_08 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RA_1LE0RF_0LB0LF_1LE0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LA_1RE0LF_0RB0RF_1RE0RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_09 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LE_0LF0LC_0LB0RA_1LG0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RE_0RF0RC_0RB0LA_1RG0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_10 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LE_1RF0RB_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RE_1LF0LB_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_11 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_0RE1LD_1RA1RF_1LF0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_0LE1RD_1LA1LF_1RF0RG_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_0LA0LE_0LG1LD_1RG0LA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LF_0RA0RE_0RG1RD_1LG0RA_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_0LF0LE_0LG1LD_1RG0LA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LF_0RF0RE_0RG1RD_1LG0RA_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_14 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE0RG_0LB0LC_1RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE0LG_0RB0RC_1LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_15 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE0RG_0LB0LG_1RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE0LG_0RB0RG_1LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_16 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE0RG_0LB1LD_1RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE0LG_0RB1RD_1LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_17 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE0RG_0LB1RB_1RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE0LG_0RB1LB_1LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_18 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE0RG_0LB1RE_1RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE0LG_0RB1LE_1LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_216_19 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RD_1RE0LE_0LB0RA_0LG1LB_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LD_1LE0RE_0RB0LA_0RG1RB_0LG0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_20 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_0LF0LE_1LD0LD_1RA1RC_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_0RF0RE_1RD0RD_1LA1LC_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_21 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_0RE0RA_1LA0LA_0LC0LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_0LE0LA_1RA0RA_0RC0RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_22 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_0RE0RA_1LA0LA_0LC0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_0LE0LA_1RA0RA_0RC0RG_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_23 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_0RE0RA_1LF0LA_0LC0LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_0LE0LA_1RF0RA_0RC0RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_216_24 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_0RE0RA_1LF0LA_0LC0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_0LE0LA_1RF0RA_0RC0RG_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
