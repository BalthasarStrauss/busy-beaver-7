(* CTL7D_2592.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2592) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_00 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LF_1RF1RA_1RG0RB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RF_1LF1LA_1LG0LB_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_01 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RB_0RE1RE_1LC0RB_1LG0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF0LB_0LE1LE_1RC0LB_1RG0RC_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_02 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1RC0LC_0RF0LB_1RG1RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1LC0RC_0LF0RB_1LG1LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_1RA0RE_1RD0RF_1LG0LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RB_1LA0LE_1LD0LF_1RG0RB_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RG1LD_1RE1LB_1RA1RB_1RG0LC_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LG1RD_1LE1RB_1LA1LB_1LG0RC_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_05 : ~halts (TM_from_str "1RB---_1RC0LA_1RD1RG_1LE0RD_0LG1LF_1LC0LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1LD1LG_1RE0LD_0RG1RF_1RC0RB_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_06 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LB_1LC1RE_0RF1RA_0RG1RD_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RB_1RC1LE_0LF1LA_0LG1LD_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_07 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_0LE0LB_0RB0LF_0LA0RG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LC_0RE0RB_0LB0RF_0RA0LG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_---1LB_1RF0RE_0LD0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_---1RB_1LF0LE_0RD0LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_09 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1RE1LG_1LB1LF_0RC0LB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1LE1RG_1RB1RF_0LC0RB_1RB0LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LF_1RG1RE_0LB1LF_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RF_1LG1LE_0RB1RF_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_11 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LC_1LE0RF_1RB0LF_0RG0LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RC_1RE0LF_1LB0RF_0LG0RE_0RD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_12 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RG_1LE0LD_1LF0RG_0RB1LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LG_1RE0RD_1RF0LG_0LB1RB_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_13 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_14 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1RF0LE_0RC0LD_0LG1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1LF0RE_0LC0RD_0RG1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_15 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1RF0LE_1RB0LD_0LG1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1LF0RE_1LB0RD_0RG1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_16 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1RF0LE_1RD0LD_0RC0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1LF0RE_1LD0RD_0LC0RC_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_17 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LC_1RF1LE_0LF0LF_0RB1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RC_1LF1RE_0RF0RF_0LB1LG_0LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2592_18 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RE_0LE1RB_1LA0LF_1LE1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LE_0RE1LB_1RA0RF_1RE1RG_0RF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_19 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LG_0LE1LD_1RA1LG_0RD0RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RG_0RE1RD_1LA1RG_0LD0LE_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_20 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LD_0RE0LC_1LF1LA_1LG1RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RD_0LE0RC_1RF1RA_1RG1LA_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_21 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LD_0LE1LC_1LF1LD_1LA0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RD_0RE1RC_1RF1RD_1RA0RG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_22 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LB0LE_0RC0LD_1RG0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1RB0RE_0LC0RD_1LG0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_23 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LB_1RF1LE_1LC0LD_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RB_1LF1RE_1RC0RD_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2592_24 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LC_1RE0LD_0LC1RF_1LC0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RC_1LE0RD_0RC1LF_1RC0LG_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
