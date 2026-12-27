(* CTL7D_2459.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2459) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0RA_1LE1RA_1RG0LF_1LE0LE_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD0LA_1RE1LA_1LG0RF_1RE0RE_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2459_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LD0LD_1RE0RF_1LB1RF_0RE0RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RD0RD_1LE0LF_1RB1LF_0LE0LG_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_02 : ~halts (TM_from_str "1RB---_0LC0LF_0RG0RD_1LE1LA_1LF1LD_1RC1LB_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LG0LD_1RE1RA_1RF1RD_1LC1RB_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LB1LF_1LA0RE_1LG0RC_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_1RB1RF_1RA0LE_1RG0LC_0RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_04 : ~halts (TM_from_str "1RB---_0LC1LB_1LE1LD_0LC0LD_1RF1RG_1RA0RE_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RE1RD_0RC0RD_1LF1LG_1LA0LE_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_05 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE1RC_0RG0RF_1RC0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE1LC_0LG0LF_1LC0RD_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_06 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE1RF_1LC1RD_0RG0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE1LF_1RC1LD_0LG0RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RA_1LE0LD_0LF0RC_0LG0LB_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LA_1RE0RD_0RF0LC_0RG0RB_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_0LE0LD_1RF0LC_1RF0RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RG_0RE0RD_1LF0RC_1LF0LA_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_1LE1RD_1RF0LF_1RA0LE_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_1RE1LD_1LF0RF_1LA0RE_1LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_10 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1LE0LC_1RC0LF_1LD0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LB_1RE0RC_1LC0RF_1RD0RF_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_11 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LB_0LD0LE_1RF1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RB_0RD0RE_1LF1RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_12 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RC_1LE1LF_1RA0LE_1LD0RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LC_1RE1RF_1LA0RE_1RD0LG_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_13 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RF_1LE0RG_1LG1LF_1RC0LE_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LF_1RE0LG_1RG1RF_1LC0RE_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_14 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LG_1RE0LF_1LF0LE_0RG1LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RG_1LE0RF_1RF0RE_0LG1RD_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_15 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LB0RG_0LF0RC_0LB0RA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_1RB0LG_0RF0LC_0RB0LA_1LD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_16 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB1RF_0RG1RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB1LF_0LG1LE_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_17 : ~halts (TM_from_str "1RB---_1LC0LE_1LE1RD_1RG0RC_0LF0RA_1RA0LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE1LD_1LG0LC_0RF0LA_1LA0RG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_18 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LC_1RE0RC_1LB1RG_1LB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD1RC_1LE0LC_1RB1LG_1RB0RF_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LG0LD_0RE0RA_0LF0LC_1LC1LD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RG0RD_0LE0LA_0RF0RC_1RC1RD_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_20 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0LC_1LE1RB_1LA1LF_0LG0LE_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0RC_1RE1LB_1RA1RF_0RG0RE_0LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_21 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LB_1RE0LC_0RD1RF_1LF0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RB_1LE0RC_0LD1LF_1RF0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2459_22 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1LA_1LB1LG_0RG1RC_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LF0RD_0RE1RA_1RB1RG_0LG1LC_1RE1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_23 : ~halts (TM_from_str "1RB---_1LC0RC_1LF0RD_0LG0RE_1LC1LA_0LD1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RF0LD_0RG0LE_1RC1RA_0RD1RB_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2459_24 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RA1RB_0RB1LA_1LG0LC_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF0RD_1LA1LB_0LB1RA_1RG0RC_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
