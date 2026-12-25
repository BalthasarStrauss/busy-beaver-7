(* CTL7D_205.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 205) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LF_1RE0LD_1LB0RG_0LB0RA_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RF_1LE0RD_1RB0LG_0RB0LA_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LG_0LA0LB_0LF0RG_1RA1LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RG_0RA0RB_0RF0LG_1LA1RC_1LE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_02 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_0RG0LB_0LF1LG_0RC0LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_0LG0RB_0RF1RG_0LC0RE_0RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_03 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_1RF0LE_0LF1LE_0RG1LD_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_1LF0RE_0RF1RE_0LG1RD_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_04 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_1LB0RE_0RA0LF_0RC1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LB_1RB0LE_0LA0RF_0LC1RG_1LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_05 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RG1LB_0LF0LB_1RA1RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LG1RB_0RF0RB_1LA1LC_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1LF_1RF1LB_1LD0LB_1RA1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1RF_1LF1RB_1RD0RB_1LA1LG_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RA_0LF0LC_0RB1LF_0RG0LB_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LA_0RF0RC_0LB1RF_0LG0RB_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RE_0LA0LB_0LF0RG_1RA1LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LE_0RA0RB_0RF0LG_1LA1RC_1LE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_09 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1RF0LB_0LD1LG_0LC0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_1LF0RB_0RD1RG_0RC0LA_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_10 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LF_1RE0LG_1RF0RB_1LG1RA_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RF_1LE0RG_1LF0LB_1RG1LA_1RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_11 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1LB0RG_1RG0LF_0RF1LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1RB0LG_1LG0RF_0LF1RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_12 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1LE1RF_0LC1RD_0RD1RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1RE1LF_0RC1LD_0LD1LA_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_1RE0RE_1RF1RA_1LC0LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RG_1LE0LE_1LF1LA_1RC0RF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_15 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_16 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_17 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_18 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_19 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LE1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_20 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_21 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_0LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_22 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_1RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_205_23 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_205_24 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE0LG_1LF1RA_1LC1LF_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE0RG_1RF1LA_1RC1RF_1RC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
