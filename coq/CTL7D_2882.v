(* CTL7D_2882.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2882) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LB_1RE0RA_1LC0RF_0LD0RG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD1RB_1LE0LA_1RC0LF_0RD0LG_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_01 : ~halts (TM_from_str "1RB---_0LC0LF_1LA0RD_1RE0LG_0RC0RD_1LG1LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RA0LD_1LE0RG_0LC0LD_1RG1RD_1RB0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_02 : ~halts (TM_from_str "1RB---_0LC0RD_1RC0RD_1LE1RG_1LF0LF_0LC0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1LC0LD_1RE1LG_1RF0RF_0RC0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_03 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_0LE0LB_0RA1RF_1RG0RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_0RE0RB_0LA1LF_1LG0LA_0RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_04 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1LE1RC_0RF1RG_1RA1RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1RE1LC_0LF1LG_1LA1LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_05 : ~halts (TM_from_str "1RB---_0LC1LC_1RD0LB_1RE0RG_0RF1RG_1LC0RA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD0RB_1LE0LG_0LF1LG_1RC0LA_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_06 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LA_0LF0LD_1RB1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RA_0RF0RD_1LB1RD_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_07 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RE_1LB0RG_1LG0RF_0LC1RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD1LE_1RB0LG_1RG0LF_0RC1LE_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_08 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LE_1LE1LA_0LF0RG_1LG0LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RE_1RE1RA_0RF0LG_1RG0RA_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_09 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LC_1RE1LG_1RA1RF_1LG1RC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RC_1LE1RG_1LA1LF_1RG1LC_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE1RF_1RF0LC_0RB0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE1LF_1LF0RC_0LB0LG_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_11 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_0LE1RF_0RG0LF_1LC0LB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RD_0RE1LF_0LG0RF_1RC0RB_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_12 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RG_1LE1LB_1RE1LF_1LA0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LG_1RE1RB_1LE1RF_1RA0RG_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RC_0LE1LG_1LF1LE_1LA0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LC_0RE1RG_1RF1RE_1RA0RG_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RG_1LE0RC_1LF0LD_0LA0LE_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LG_1RE0LC_1RF0RD_0RA0RE_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_15 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LE_0RE0RD_1RA1LF_0LG0LE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RE_0LE0LD_1LA1RF_0RG0RE_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_16 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LE_1RE0RF_1LC0LC_1RG0LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RE_1LE0LF_1RC0RC_1LG0RA_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_17 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1RB0LF_1LF1RG_1RD1LD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_1LB0RF_1RF1LG_1LD1RD_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_18 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LA_1RE0LF_1LF0LE_0RG1LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RA_1LE0RF_1RF0RE_0LG1RD_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_19 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RA_0RE0LA_1LF1RB_0LG0LF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LA_0LE0RA_1RF1LB_0RG0RF_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_20 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1LG_0LA1LD_0RF0LC_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1RG_0RA1RD_0LF0RC_0RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_21 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1LG_0LA1LD_0RF0LC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1RG_0RA1RD_0LF0RC_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_22 : ~halts (TM_from_str "1RB---_0RC1RG_1LC0RD_1LE0LD_1RF0LG_1RB1RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RC0LD_1RE0RD_1LF0RG_1LB1LE_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2882_23 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_1RE0LF_1LB1RC_0LD0LE_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_1LE0RF_1RB1LC_0RD0RE_0LC1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2882_24 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0RF_1RE1RD_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD0LF_1LE1LD_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
