(* CTL7D_477.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 477) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LC_0LE0RF_1RF0LB_1LC1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD0RC_0RE0LF_1LF0RB_1RC1LG_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_01 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_0LC1LG_1RE0RF_1RB0RA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE0RD_0RC1RG_1LE0LF_1LB0LA_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_02 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LG_0RA1RB_0LD1RC_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RG_0LA1LB_0RD1LC_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_03 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_1LE0RF_1RB0LF_0RG0LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD1LC_1RE0LF_1LB0RF_0LG0RE_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_477_04 : ~halts (TM_from_str "1RB---_1LC0RC_1LD0LC_1RE0LC_1RB0RF_1RB0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD0RC_1LE0RC_1LB0LF_1LB0LG_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_05 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_1LE0RB_0RF0LC_1RG1RE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RB_1RE0LB_0LF0RC_1LG1LE_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_1RG0LE_1LE1LF_0LC---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_1LG0RE_1RE1RF_0RC---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_477_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LB0LD_1LE0LG_0RF1RC_1RD1RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RB0RD_1RE0RG_0LF1LC_1LD1LG_1LB1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_477_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RA1RC_0LF0RG_1RA0RB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_1LA1LC_0RF0LG_1LA0LB_1LF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1LF1RC_1RF0LG_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1RF1LC_1LF0RG_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RG_1RF0LC_0RA1RD_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LG_1LF0RC_0LA1LD_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1RB1RA_1RG1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1LB1LA_1LG1LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_1RB0RF_0RG1RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_1LB0LF_0LG1LA_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_13 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LC_1RE0LD_0LC0RF_1RG0RB_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RC_1LE0RD_0RC0LF_1LG0LB_0LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_14 : ~halts (TM_from_str "1RB---_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_477_15 : ~halts (TM_from_str "1RB---_1LC1LG_1RF0LD_1RE0LB_1LD0RF_0RA0RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LF0RD_1LE0RB_1RD0LF_0LA0LD_1RB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_16 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1LC_0RE0LG_0RA1RF_0RD1RB_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD1RC_0LE0RG_0LA1LF_0LD1LB_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_17 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_1RA0LF_1LC0RC_0LE1LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_1LA0RF_1RC0LC_0RE1RC_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_18 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_1LE0LC_1LA0LG_0RE0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_1RE0RC_1RA0RG_0LE0LB_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_19 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RE1LD_0RF0LC_1RD1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1LE1RD_0LF0RC_1LD1RA_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_20 : ~halts (TM_from_str "1RB---_1LC1RG_0RF0LD_0LE1LD_1RC1LE_1RB0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LF0RD_0RE1RD_1LC1RE_1LB0RE_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_21 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_22 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1LC1LG_1RG1RF_1RA0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE1RD_1RC1RG_1LG1LF_1LA0LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_23 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_0RG0LE_1RB1LE_0RD0RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LF_0LG0RE_1LB1RE_0LD0LE_0RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_477_24 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RB_1LE1RA_1LF0LE_0LG1LG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LB_1RE1LA_1RF0RE_0RG1RG_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
