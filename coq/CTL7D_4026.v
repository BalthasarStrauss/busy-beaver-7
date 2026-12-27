(* CTL7D_4026.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4026) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1RB1LE_0RF0LF_1RG0LC_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1LB1RE_0LF0RF_1LG0RC_0RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LE_1RG0LC_0LF1LC_1LA0LB_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RE_1LG0RC_0RF1RC_1RA0RB_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_03 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1LE0LD_0LF0RB_1LB0LA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1RE0RD_0RF0LB_1RB0RA_1LE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4026_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RG_1LF0RE_1RA0LD_1LB1LF_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LG_1RF0LE_1LA0RD_1RB1RF_0RE1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_05 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_1LE1RC_1LF0LF_0RG0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_1RE1LC_1RF0RF_0LG0RE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_06 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_1RD1LD_1RB0RG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_1LD1RD_1LB0LG_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_08 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_1LE1RD_1LA0LC_1LC0RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RF_1RE1LD_1RA0RC_1RC0LA_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4026_09 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RF_1LF1LE_0LD1LD_1LA0RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LF_1RF1RE_0RD1RD_1RA0LD_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LC_1LE0RF_0LF1LE_1RF1RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RC_1RE0LF_0RF1RE_1LF1LB_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RF_1LF0LE_1LG1LF_0RB0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LF_1RF0RE_1RG1RF_0LB0RC_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4026_12 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RG_1RE0RB_1LD0RF_0LB0LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LG_1LE0LB_1RD0LF_0RB0RF_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_13 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RA_0RE0RD_1LF0LA_1LG0LF_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD1LA_0LE0LD_1RF0RA_1RG0RF_0RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_14 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RE_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD1LE_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_15 : ~halts (TM_from_str "1RB---_1RC1RB_0RD1LC_1RE0LE_1LF1RA_1RG0LF_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0LD1RC_1LE0RE_1RF1LA_1LG0RF_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_16 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_0RF0LE_1RB0LD_1LE0LA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_0LF0RE_1LB0RD_1RE0RA_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_17 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_18 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RA_1RE0LF_1LF1RA_1RD0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LA_1LE0RF_1RF1LA_1LD0RG_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_19 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RA_0LE0LD_1RD0LF_1RG0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LA_0RE0RD_1LD0RF_1LG0LA_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_20 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LG_1RE0RG_1RF0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RG_1LE0LG_1LF0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_21 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_0LE0LC_0RF0LD_1RG1RA_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_0RE0RC_0LF0RD_1LG1LA_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_22 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1LB0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1RB0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_23 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LC_1LA0LC_0RB1RF_0RC1RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RC_1RA0RC_0LB1LF_0LC1LG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4026_24 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RC_0LE0LD_0RB1LF_1LA1LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LC_0RE0RD_0LB1RF_1RA1RG_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
