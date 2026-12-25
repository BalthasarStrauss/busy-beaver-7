(* CTL7D_203.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 203) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_00 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RF_1LE0RB_0LF0LA_1LG0LC_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD1LF_1RE0LB_0RF0RA_1RG0RC_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_01 : ~halts (TM_from_str "1RB---_1RC0LB_1LC0LD_0LE0LB_0LF0LE_1RF1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RC0RD_0RE0RB_0RF0RE_1LF1LG_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_02 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RG_0LE1LD_0LF0LC_1RA1RC_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LG_0RE1RD_0RF0RC_1LA1LC_0RE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_03 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1LE_0LE0LD_1RF0LC_1RG0RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1RE_0RE0RD_1LF0RC_1LG0LD_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_04 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1LE_0LE0LD_1RF0LC_1RG1RF_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1RE_0RE0RD_1LF0RC_1LG1LF_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_05 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RA_1RE1RG_0LF1RG_1LB0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LA_1LE1LG_0RF1LG_1RB0LG_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_06 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RG_1LE1RC_0LB0LF_0LD1LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LG_1RE1LC_0RB0RF_0RD1RE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_203_07 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LB_1LE1RF_0LB0RD_0RE1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD1RB_1RE1LF_0RB0LD_0LE1LG_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_203_08 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LB_1LE1RF_0LB0RD_0RE1RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD1RB_1RE1LF_0RB0LD_0LE1LG_1RE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_09 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LC_1RE0RG_1LF1RD_0LA0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD1RC_1LE0LG_1RF1LD_0RA0RG_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_10 : ~halts (TM_from_str "1RB---_1RC0LC_1LB0LD_0LB1RE_1RF0RG_1LD0RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RB0RD_0RB1LE_1LF0LG_1RD0LA_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_11 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RF_0LA1LE_1LG0LC_0RC0RB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LF_0RA1RE_1RG0RC_0LC0LB_0RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_12 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RF_0LA1LE_1LG0LC_0RC0RB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LF_0RA1RE_1RG0RC_0LC0LB_1RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1RF1LE_0LF1LD_0RA1RC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LG_1LF1RE_0RF1RD_0LA1LC_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_14 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LB_1LC1RE_0RF1RA_1RG1RD_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RB_1RC1LE_0LF1LA_1LG1LD_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_15 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LB_1RE1LF_1LB1RF_0RG0LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RB_1LE1RF_1RB1LF_0LG0RD_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_16 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LE_1LE0RG_1RB0LF_0LB0RC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RE_1RE0LG_1LB0RF_0RB0LC_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_17 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1LC_0RE0RG_0RF1RA_0LG0LA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1RC_0LE0LG_0LF1LA_0RG0RA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_203_18 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1LG_0RE0LE_0RF0RA_1LA0LB_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1RG_0LE0RE_0LF0LA_1RA0RB_0RB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_19 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LB_0LE0RG_0LF1LD_1RG1LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0RB_0RE0LG_0RF1RD_1LG1RC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_20 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LG_1RE1LF_1LD0RC_1RE1LB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0RG_1LE1RF_1RD0LC_1LE1RB_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_203_21 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RA_1LE0RF_1RF1LG_0RB1LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0LA_1RE0LF_1LF1RG_0LB1RG_1LD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_22 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1LB_1RE0LG_0RF0LB_1LG0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1RB_1LE0RG_0LF0RB_1RG0LB_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_23 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RE_1LE0LC_1LB0RF_1RC0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LE_1RE0RC_1RB0LF_1LC0LG_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_203_24 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RE_1LE0LC_1LB0RF_1RC0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LE_1RE0RC_1RB0LF_1LC0LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
