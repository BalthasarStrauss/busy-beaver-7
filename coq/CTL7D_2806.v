(* CTL7D_2806.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2806) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RG_1RE0LF_0LG1RC_0RC0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LG_1LE0RF_0RG1LC_0LC0RD_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_01 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RD_1RE0LE_1RF0LG_1LB0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LD_1LE0RE_1LF0RG_1RB0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2806_02 : ~halts (TM_from_str "1RB---_0LC0LC_1LD0LD_1RE0RF_1LB1RF_0RE0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RD0RD_1LE0LF_1RB1LF_0LE0LG_0RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_03 : ~halts (TM_from_str "1RB---_0LC0RD_0RE0LD_1LB1RB_1RF0LA_1LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LE0RD_1RB1LB_1LF0RA_1RD1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LD_1LE0LF_1RB0LC_0RA1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RD_1RE0RF_1LB0RC_0LA1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_05 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RF1RE_1RB0LB_1RA0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD1RC_0LF1LE_1LB0RB_1LA0LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_06 : ~halts (TM_from_str "1RB---_0LC1LE_1RA0RD_1LB1RF_1LF0LB_0RC1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LA0LD_1RB1LF_1RF0RB_0LC1LG_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_07 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1RF_0LA1LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1LF_0RA1RG_0RD1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_0RE1RB_1LF0RA_0LB0RC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RE_0LE1LB_1RF0LA_0RB0LC_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_09 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_0RE0RC_1LF0LC_0LG0RD_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_0LE0LC_1RF0RC_0RG0LD_1LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE0LB_0LG1LA_1LF1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_0RE0RB_0RG1RA_1RF1RE_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0LE0LF_1RA0LD_1LC0LC_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_0RE0RF_1LA0RD_1RC0RC_1LD1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_12 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RE_1RC0LG_1RF0RD_1LC1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD1LE_1LC0RG_1LF0LD_1RC1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE1RA_1RD1LF_1RC0LE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RB0RD_1RE1LA_1LD1RF_1LC0RE_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE0RB_1RF0LF_1LC0RA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RD_1RE0LB_1LF0RF_1RC0LA_0RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_15 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RB_1LC0LA_0LF1LE_0LG0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LB_1RC0RA_0RF1RE_0RG0RE_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_16 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RA_1RE0LC_1RB1RF_1LD0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LA_1LE0RC_1LB1LF_1RD0RG_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2806_17 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LB_1RE0LG_0RF1RF_1LD0RD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RB_1LE0RG_0LF1LF_1RD0LD_1RC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_18 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0RG_0LF0LD_1LA0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0LG_0RF0RD_1RA0LG_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_19 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_1LE1RG_1RF1LF_1RB0LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1LA_1RE1LG_1LF1RF_1LB0RE_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_20 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RF_1LE0RE_1RG1LF_0LD1LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LF_1RE0LE_1LG1RF_0RD1RD_0LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_21 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1LE_0LC0RG_1RF0LE_1LG0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1RE_0RC0LG_1LF0RE_1RG0LD_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_22 : ~halts (TM_from_str "1RB---_1LB0RC_0LE0RD_1LE0LC_1RF1LC_0RC1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RE0LD_1RE0RC_1LF1RC_0LC1LG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_23 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RC_1RF0LE_1RG0LC_1RB0RE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LC_1LF0RE_1LG0RC_1LB0LE_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2806_24 : ~halts (TM_from_str "1RB---_1LC0RA_1RD0LB_1RE0RC_0LF0RF_1RC0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD0RB_1LE0LC_0RF0LF_1LC0RG_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
