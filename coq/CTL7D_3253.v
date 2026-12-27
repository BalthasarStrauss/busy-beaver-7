(* CTL7D_3253.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3253) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LF0RD_1LE0RD_0LF0RF_1RG0RB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RF0LD_1RE0LD_0RF0LF_1LG0LB_1LD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_01 : ~halts (TM_from_str "1RB---_0LC0RC_1RD0LD_0RE0LF_1LB0RC_1LG1LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LD0RD_0LE0RF_1RB0LC_1RG1RA_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_1LC0RG_1RB1LF_1RD1LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RE0RD_1RC0LG_1LB1RF_1LD1RA_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_03 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LB1LG_0RF0RE_1LD0RC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LE0RD_1RB1RG_0LF0LE_1RD0LC_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3253_04 : ~halts (TM_from_str "1RB---_0RC0LB_1LB0RD_1RE1RF_1LF0LE_1RG0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RB0LD_1LE1LF_1RF0RE_1LG0RG_1RD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3253_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RG_1RE0LF_1RF0RB_1LD1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LG_1LE0RF_1LF0LB_1RD1RD_1RF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_06 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1RA_1LE1LE_1LF0LD_1RG0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD1LA_1RE1RE_1RF0RD_1LG0RE_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_07 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0LG_1RE0LC_1RF0RD_1RG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD0RG_1LE0RC_1LF0LD_1LG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_08 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RA_1LE0LG_0RF0LD_1RG1LA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LA_1RE0RG_0LF0RD_1LG1RA_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LC1LD_1LE0LD_1RB1LE_0RE0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC1RD_1RE0RD_1LB1RE_0LE0RG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_10 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LD_1LE1RA_1RD1LF_1RC0LE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RD_1RE1LA_1LD1RF_1LC0RE_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_11 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LA_1LE1LC_1RB0LF_1LD1LG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RA_1RE1RC_1LB0RF_1RD1RG_0LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_12 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RG0LF_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LG0RF_0LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_13 : ~halts (TM_from_str "1RB---_0RC1LD_1LC0RB_0RE0LF_0LF1LE_1LG0LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RC0LB_0LE0RF_0RF1RE_1RG0RE_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_14 : ~halts (TM_from_str "1RB---_0RC1LD_1LC0RB_1RB0LE_1LF0LG_0LA1RD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RC0LB_1LB0RE_1RF0RG_0RA1LD_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_15 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RA_1LE0LE_1RF1LD_0RC1RD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LA_1RE0RE_1LF1RD_0LC1LD_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_16 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_1LE0LA_1LG0RF_1RA1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_1RE0RA_1RG0LF_1LA1RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_17 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LF_1LE0RG_1LB0LD_1RB0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RF_1RE0LG_1RB0RD_1LB0RA_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_18 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RG_0LE0LG_1LF0LB_0LA1LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LG_0RE0RG_1RF0RB_0RA1RE_1LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_19 : ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_0RA0LF_1RG1RB_1LB0LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RC0RD_0LA0RF_1LG1LB_1RB0RE_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_20 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1RB0LF_1LF1RG_1RA1LD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_1LB0RF_1RF1LG_1LA1RD_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3253_21 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_1RE0LF_1LB1RC_0LD0LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_1LE0RF_1RB1LC_0RD0RE_0LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_22 : ~halts (TM_from_str "1RB---_1LC0LA_1RD0LD_1LE0RF_1LB0LC_1LE1RG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LD0RD_1RE0LF_1RB0RC_1RE1LG_0LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_23 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC1LA_0LD0RF_1RG0RG_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE1RD_1RC1RA_0RD0LF_1LG0LG_0LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3253_24 : ~halts (TM_from_str "1RB---_1LC0LD_0LD0LB_0LE0LC_1RD0LF_1RF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RD0RB_0RE0RC_1LD0RF_1LF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
