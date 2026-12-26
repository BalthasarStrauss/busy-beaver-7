(* CTL7D_1680.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1680) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF1LG_0LG1RE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF1RG_0RG1LE_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_01 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RG_1LF0LE_0RA0LD_1RF0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LG_1RF0RE_0LA0RD_1LF0LD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_02 : ~halts (TM_from_str "1RB---_0LC0LA_1LE0LD_1LC0RD_1RF1LG_0LG0RE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1RE0RD_1RC0LD_1LF1RG_0RG0LE_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_03 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_1RG1RD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_1LG1LD_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_04 : ~halts (TM_from_str "1RB---_0LC0RC_1RF1LD_0RD0LE_1LC0LG_1RE1RC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LF1RD_0LD0RE_1RC0RG_1LE1LC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_05 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LC_1RE0LB_1LB1RG_0LE1RF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RC_1LE0RB_1RB1LG_0RE1LF_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1680_06 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1LB1LE_1RF1LA_0LE0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1RB1RE_1LF1RA_0RE0LG_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_07 : ~halts (TM_from_str "1RB---_0LC1RA_1LC0RD_1LE1RG_1LF0LF_1RG0LE_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_1RC0LD_1RE1LG_1RF0RF_1LG0RE_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LC1LD_1LE1RB_0LF0LE_1RA0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RC1RD_1RE1LB_0RF0RE_1LA0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_09 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_0LE0LD_1RC1LE_0RB1LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_0RE0RD_1LC1RE_0LB1RF_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RD_1RG1LE_1LF0LE_0LG0LB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LD_1LG1RE_1RF0RE_0RG0RB_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_11 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LD_1RE0LC_1RF0RA_1LC1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1RD_1LE0RC_1LF0LA_1RC1LG_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_12 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1LB1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1RB1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_13 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RF_1LB0RA_1LF0LG_1RC0LE_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LF_1RB0LA_1RF0RG_1LC0RE_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_14 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1LD0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1RD0LG_0LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_15 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LF_1RE1RB_0RF1RD_1RG0LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RF_1LE1LB_0LF1LD_1LG0RC_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_16 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1LE0RA_0RC0LD_1RE0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_1RE0LA_0LC0RD_1LE0RG_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_17 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_1RF1RA_0LF0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_1LF1LA_0RF0RA_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_18 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LG_1RE0LA_0RF0RB_1LG0LF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RG_1LE0RA_0LF0LB_1RG0RF_1RC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_19 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_1RB0LF_1LC0LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1RE0LB_1LB0RF_1RC0RG_0RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_20 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RG_0LE1LE_0LF0LD_1RA1RC_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LG_0RE1RE_0RF0RD_1LA1LC_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_21 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LG_0LE0LC_1LA0LD_1RG1RA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RG_0RE0RC_1RA0RD_1LG1LA_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_22 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RC_1LE0RG_1LF0LC_1LB0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LC_1RE0LG_1RF0RC_1RB0RF_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_23 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LG_0LE0LC_1RG1RF_0LC1RE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RG_0RE0RC_1LG1LF_0RC1LE_0LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1680_24 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LB_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RB_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
