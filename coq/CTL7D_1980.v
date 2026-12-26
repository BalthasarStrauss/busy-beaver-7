(* CTL7D_1980.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1980) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RG_1RE0LF_1RB1RC_1RB0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LG_1LE0RF_1LB1LC_1LB0RD_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_01 : ~halts (TM_from_str "1RB---_0LC0LB_0LD1LC_1RD0RE_0LF1RF_1RA0RG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0RD1RC_1LD0LE_0RF1LF_1LA0LG_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_02 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LB_1RE0LB_1RF0RC_1LE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RB_1LE0RB_1LF0LC_1RE0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_03 : ~halts (TM_from_str "1RB---_0LC0RA_1LE1RD_0RC0RF_0LF1LD_1RG0LE_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1RE1LD_0LC0LF_0RF1RD_1LG0RE_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_04 : ~halts (TM_from_str "1RB---_0LC0RB_1LG1LD_1RE0LB_1RA0RF_1RD1RF_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1RG1RD_1LE0RB_1LA0LF_1LD1LF_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_05 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LB1LC_1RF1RF_0RG0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RB1RC_1LF1LF_0LG0LD_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_06 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1RD_0RB0RG_1RF1LC_1RA0LF_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RE1LD_0LB0LG_1LF1RC_1LA0RF_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_07 : ~halts (TM_from_str "1RB---_0LC0RF_1LF0RD_0RE0LD_1LB0LE_0RG0LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RF0LD_0LE0RD_1RB0RE_0LG0RD_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1980_08 : ~halts (TM_from_str "1RB---_0LC1LB_1LD0LD_1RE0LF_1LF0RG_1LA0LC_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD0RD_1LE0RF_1RF0LG_1RA0RC_0LE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_09 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LC_0RE0LB_0RF1RE_1RA1RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD1RC_0LE0RB_0LF1LE_1LA1LG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_10 : ~halts (TM_from_str "1RB---_0LC1LE_1RD0LB_0RE1LB_1LF0RD_1LG0RB_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LD0RB_0LE1RB_1RF0LD_1RG0LB_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1980_11 : ~halts (TM_from_str "1RB---_0LC1RC_1LD1LC_1LE0LB_0RF1RG_0RC1RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RD1RC_1RE0RB_0LF1LG_0LC1LF_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_12 : ~halts (TM_from_str "1RB---_0LC1RC_1RD0LD_1LE0RF_1LF0LG_1RD1LA_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LD0RD_1RE0LF_1RF0RG_1LD1RA_0RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_13 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0LE_1RE1RG_1LF0LE_0LB1LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD0RE_1LE1LG_1RF0RE_0RB1RC_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1980_14 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_1LB0LC_0RB1RF_1RB0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LE_1RB0RC_0LB1LF_1LB0LG_0LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_15 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE0LD_1RF0LC_1LC0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LG_0RE0RD_1LF0RC_1RC0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_16 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_0RG0RB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_0LG0LB_0LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_17 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RD_1RE0LF_0LD1RA_1LD1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LD_1LE0RF_0RD1LA_1RD1RG_0RF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_18 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1LE0RD_0RG1LF_1LC1LB_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_1RE0LD_0LG1RF_1RC1RB_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_19 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RF_1LE1LG_0RB0LF_0LD1RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LF_1RE1RG_0LB0RF_0RD1LA_1LE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_20 : ~halts (TM_from_str "1RB---_0RC0RD_0LC1LD_1RE0LF_1RA0RE_1LB0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RC1RD_1LE0RF_1LA0LE_1RB0LG_0RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_21 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LC_1RE0LG_0RB0RF_1LB1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RC_1LE0RG_0LB0LF_1RB1LA_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_22 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RA_0RE0LF_1RC1LA_0LG1LB_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LA_0LE0RF_1LC1RA_0RG1RB_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_23 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LE_0LE1LD_1RB0LC_1RG0RD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RE_0RE1RD_1LB0RC_1LG0LD_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1980_24 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0LF_1RA1RF_1LB0LC_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0RF_1LA1LF_1RB0RC_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
