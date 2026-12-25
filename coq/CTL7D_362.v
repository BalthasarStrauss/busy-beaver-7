(* CTL7D_362.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 362) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_00 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RA_1LE1RB_1RG0LF_1LE0LE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LA_1RE1LB_1LG0RF_1RE0RE_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_362_01 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0RF_1LB1RE_0RB0LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE0LF_1RB1LE_0LB0RB_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_362_02 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0RF_1LB1RE_0RB0LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE0LF_1RB1LE_0LB0RE_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1RE0RA_1LB1RF_0LG0RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1LE0LA_1RB1LF_0RG0LD_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_04 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1LE0RA_1LB0LF_0LG0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_1RE0LA_1RB0RF_0RG0RE_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_05 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_1RF1LB_1LB0RD_1LF0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_1LF1RB_1RB0LD_1RF0LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_06 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RA_1LG0LF_1LB1RD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LA_1RG0RF_1RB1LD_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_07 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RC_1LD0RB_1LF1RG_0LE1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LC_1RD0LB_1RF1LG_0RE1RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_08 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RD_1LE0RE_1LB0LA_0LC0LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LD_1RE0LE_1RB0RA_0RC0RG_0RC0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_362_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1LE1RG_0LB0LA_1LB1RE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1RE1LG_0RB0RA_1RB1LE_0RE0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1RE0RA_1LB1LF_1LB0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1LE0LA_1RB1RF_1RB0RG_1RF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_11 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LB_1RE1LF_0RF0RG_1LC0LC_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RB_1LE1RF_0LF0LG_1RC0RC_0LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LC_1RE0RC_1LB1RG_1LB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RC_1LE0LC_1RB1LG_1RB0RF_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_13 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1RE0LB_1LF1LG_0LA1LE_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1LE0RB_1RF1RG_0RA1RE_0RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0RF0LE_1RB0LD_1LE0LA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0LF0RE_1LB0RD_1RE0RA_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_15 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1RF0LE_1RB0LD_1RB1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1LF0RE_1LB0RD_1LB1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_16 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RB_1RE1RA_1LF1RC_1LB0LF_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LB_1LE1LA_1RF1LC_1RB0RF_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0LA1LE_1RG1RF_0LB0LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0RA1RE_1LG1LF_0RB0RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_18 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE0LF_1LB0LD_1LD0RB_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE0RF_1RB0RD_1RD0LB_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_19 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1RA_1RE1LB_1LF0LF_0LG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1LA_1LE1RB_1RF0RF_0RG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_20 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1LB1LE_0LD1LF_0RB1LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1RB1RE_0RD1RF_0LB1RA_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_21 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_1LE1RB_1RG0LF_1LE0LE_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LA_1RE1LB_1LG0RF_1RE0RE_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_22 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LC_1RF0LE_1LC1LB_0RG0RD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RC_1LF0RE_1RC1RB_0LG0LD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_23 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_1LE0LC_1RF0RD_1RB0RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RE_1RE0RC_1LF0LD_1LB0LG_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_362_24 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LF_1RE0LB_1LF0RC_1RG0LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RF_1LE0RB_1RF0LC_1LG0RE_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
