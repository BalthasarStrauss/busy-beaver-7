(* CTL7D_5517.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5517) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0RD_1RC1RE_0RF0LB_1RG0RA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE0LD_1LC1LE_0LF0RB_1LG0LA_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_0RC1RD_1LF0RF_1RD1LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_0LC1LD_1RF0LF_1LD1RB_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0LD_0LE0RC_1LC1RB_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LF0RD_0RE0LC_1RC1LB_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_03 : ~halts (TM_from_str "1RB---_0LC0RE_0LF1LD_1LE0LC_1RF1LG_1RB0RB_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RF1RD_1RE0RC_1LF1RG_1LB0LB_0LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LC_0RA1LE_0LB1LA_0RG1LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RC_0LA1RE_0RB1RA_0LG1RB_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_05 : ~halts (TM_from_str "1RB---_0LC1RC_1RF1LD_1LE0LC_0RB0LG_0LF0RA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LF1RD_1RE0RC_0LB0RG_0RF0LA_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_06 : ~halts (TM_from_str "1RB---_0LC1RD_0RF1LD_0LE0LF_1LC0RB_0RG0RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LF1RD_0RE0RF_1RC0LB_0LG0LA_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LA_1LE0LA_1LA1LF_0RG0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RA_1RE0RA_1RA1RF_0LG0RG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RE_0LE1LD_1LF1LB_0LB1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LE_0RE1RD_1RF1RB_0RB1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_09 : ~halts (TM_from_str "1RB---_0RC0RD_1RD---_1LE0RG_0RG1LF_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD---_1RE0LG_0LG1RF_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LB1LD_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RB1RD_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD1RA_1LE0RC_1RG0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD1LA_1RE0LC_1LG0LB_0RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LD0RA_1LF0RB_0LF1RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_0RD0LA_1RF0LB_0RF1LB_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RC_0RC1LE_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LC_0LC1RE_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_14 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0LB_0LE1RA_1LF0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0RB_0RE1LA_1RF0LG_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_15 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_0RE1RC_1LF1LE_0LG0RB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_0LE1LC_1RF1RE_0RG0LB_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5517_16 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LE_1LC1RE_0RA0LF_0LG0LC_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0RE_1RC1LE_0LA0RF_0RG0RC_0LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_17 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RB_0RE0RG_1LF1LD_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LB_0LE0LG_1RF1RD_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_18 : ~halts (TM_from_str "1RB---_1LB0RC_1LD1RC_1LF0LE_0RE0RC_1LG0LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1RD1LC_1RF0RE_0LE0LC_1RG0RD_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_19 : ~halts (TM_from_str "1RB---_1LC0LC_1LA1LD_0RE1LF_1LB0RD_1RG0LB_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RA1RD_0LE1RF_1RB0LD_1LG0RB_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_20 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1RD_0RA0RB_1RA1LF_0LD0LB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RE1LD_0LA0LB_1LA1RF_0RD0RB_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_21 : ~halts (TM_from_str "1RB---_1LC0RA_0RF0LD_0LE1LC_1RA0RB_1RE1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LF0RD_0RE1RC_1LA0LB_1LE1LG_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_22 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0RD_1RC1LA_1LG1LF_1RE1LD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0LD_1LC1RA_1RG1RF_1LE1RD_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_23 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0RB_1LE1RD_1LF1LG_1LA1LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LC0LB_1RE1LD_1RF1RG_1RA1RC_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5517_24 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RF1RE_0LB1RD_1LE0RB_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LF1LE_0RB1LD_1RE0LB_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
