(* CTL7D_2770.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2770) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_00 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RB_1LE1LD_1LA0LD_0RD1RG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LB_1RE1RD_1RA0RD_0LD1LG_0LG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_01 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_0RE1LE_1RF1RB_1LD0LF_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_0LE1RE_1LF1LB_1RD0RF_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_02 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RF_0LE0LD_1RE0LC_0RG0RA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LF_0RE0RD_1LE0RC_0LG0LA_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2770_03 : ~halts (TM_from_str "1RB---_1LC0LA_0LD1LB_1RE0LF_1RF1RD_0RG0RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0RD1RB_1LE0RF_1LF1LD_0LG0LE_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2770_04 : ~halts (TM_from_str "1RB---_1LC0LB_1LG1RD_0RD0RE_1LF0LC_0LF1LB_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RG1LD_0LD0LE_1RF0RC_0RF1RB_0RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_05 : ~halts (TM_from_str "1RB---_1LC0LD_0LD1LB_1RE0RG_1RF1RG_0RA0RD_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RD1RB_1LE0LG_1LF1LG_0LA0LD_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0RD_1RE0RB_1LF0RA_0RF0LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LC0LD_1LE0LB_1RF0LA_0LF0RG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_07 : ~halts (TM_from_str "1RB---_1LC0LG_0LA1LD_1LE1LD_1RF0LB_0LA0RG_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RA1RD_1RE1RD_1LF0RB_0RA0LG_0LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_08 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LE0LD_1RF0LC_1RG0RC_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RA_0RE0RD_1LF0RC_1LG0LC_0RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC1LC_1RF0RG_1LG1RA_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_1RC1RC_1LF0LG_1RG1LA_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RE1RD_1RA1RE_1LF0RC_0LD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE1LD_1LA1LE_1RF0LC_0RD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_11 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LB_1LE0LC_1RE0RF_0RA1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD1RB_1RE0RC_1LE0LF_0LA1LG_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_1LC1RE_0RB1RB_1LG0LC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_1RC1LE_0LB1LB_1RG0RC_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE0RB_1RF0LE_0LG0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE0LB_1LF0RE_0RG0LG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0RD_1RG1RC_1LF0RA_1LG0LE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0LD_1LG1LC_1RF0LA_1RG0RE_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_15 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_1RE1RA_1LF1LE_0LD0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LC_1LE1LA_1RF1RE_0RD0RG_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_16 : ~halts (TM_from_str "1RB---_1LC1LC_1RE1LD_1LC0LB_0RA1RF_0RG1RE_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_1LE1RD_1RC0RB_0LA1LF_0LG1LE_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2770_17 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0LD_0LB1LD_1RF0RA_1RG0LG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RE0RD_0RB1RD_1LF0LA_1LG0RG_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_18 : ~halts (TM_from_str "1RB---_1LC1LE_1RG0LD_1LE0LC_1RF1LC_1RA1LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LG0RD_1RE0RC_1LF1RC_1LA1RG_0LB0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_19 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1RC0LE_1LD0RG_0LE1LA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF0LD_1LC0RE_1RD0LG_0RE1RA_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_20 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LB_0RF1RE_1RB0LF_1RA1RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD1RB_0LF1LE_1LB0RF_1LA1LD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_21 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LD_0LB1LE_1RF0LF_1RF0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RD_0RB1RE_1LF0RF_1LF0LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_22 : ~halts (TM_from_str "1RB---_1LC1RD_0LA1RB_1LE0RD_1RG0LF_0LE0LB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA1LB_1RE0LD_1LG0RF_0RE0RB_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_23 : ~halts (TM_from_str "1RB---_1LC1RD_0RB1LA_1LF0LE_1LE0LB_1LB1RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LB1RA_1RF0RE_1RE0RB_1RB1LG_0LD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2770_24 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RB_0RE1RE_1LC0RB_1LG0LC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF0LB_0LE1LE_1RC0LB_1RG0RC_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
