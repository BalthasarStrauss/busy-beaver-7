(* CTL7D_207.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 207) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_00 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RB_1LE0RE_0LF1LF_1RG0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LB_1RE0LE_0RF1RF_1LG0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LE1RG_0LB0LG_1LB1LD_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LE_1RE1LG_0RB0RG_1RB1RD_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LF_0LE0LD_0LF0RG_1RF0RA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RF_0RE0RD_0RF0LG_1LF0LA_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_03 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_04 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_0RG0LE_0RC0LF_0LE1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_0LG0RE_0LC0RF_0RE1RG_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RB_0RF0LE_1RD1LB_1RG0LE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LB_0LF0RE_1LD1RB_1LG0RE_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_07 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RD_1RE0LE_1LC0RF_1RG0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LD_1LE0RE_1RC0LF_1LG0RF_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_207_08 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_0LE0LD_1RE0LF_0LG0RA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_0RE0RD_1LE0RF_0RG0LA_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RC1LE_1RG1LD_0LE0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LC1RE_1LG1RD_0RE0RF_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RE0LD_0LB0RC_1LD1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LE0RD_0RB0LC_1RD1RG_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_207_11 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_1RF0LE_0LD0LC_1RB0RA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_1LF0RE_0RD0RC_1LB0LA_0LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LB_1RE0RF_1LB0RG_1RA0LG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RB_1LE0LF_1RB0LG_1LA0RG_0LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1LE1RG_1LB0LF_0RC0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1RE1LG_1RB0RF_0LC0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RD_0LE0RF_1LC1LE_1RA0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LD_0RE0LF_1RC1RE_1LA0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_15 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RF_1LE0LG_0RC0LB_0LA0LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LF_1RE0RG_0LC0RB_0RA0RG_1LE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_16 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE1RA_1LB1RB_1RB0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LE_0LE1LA_1RB1LB_1LB0RG_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_17 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RG_1LF0LF_0LB0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_1RE0LG_1RF0RF_0RB0RE_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_18 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RB_1RE0RD_1RF0RA_1LG1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LB_1LE0LD_1LF0LA_1RG1RG_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_19 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1RA1RE_1LF1LC_1RD1LB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LF_1LA1LE_1RF1RC_1LD1RB_0RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_20 : ~halts (TM_from_str "1RB---_1RC0LG_0LD1LF_1RD0RE_1RF1RA_1LB0RB_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD1RF_1LD0LE_1LF1LA_1RB0LB_0RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_21 : ~halts (TM_from_str "1RB---_1RC0LG_0LD1LF_1RD0RE_1RF1RA_1LB0RB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD1RF_1LD0LE_1LF1LA_1RB0LB_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_207_22 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1LD0RE_1RF1LE_0RA1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_1RD0LE_1LF1RE_0LA1LB_0LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_207_23 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LF_0RE0RA_1LF0RG_1RG0LF_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RF_0LE0LA_1RF0LG_1LG0RF_0RB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_207_24 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LF_1RE1RC_0LC1RA_1LG1LC_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RF_1LE1LC_0RC1LA_1RG1RC_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
