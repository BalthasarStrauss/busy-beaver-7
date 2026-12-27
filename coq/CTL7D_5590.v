(* CTL7D_5590.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5590) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_0RA0RG_1LC1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_0LA0LG_1RC1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_01 : ~halts (TM_from_str "1RB---_0LC1RB_0RF1RD_1LE1RF_1RC0LE_1LB1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_0LF1LD_1RE1LF_1LC0RE_1RB1LG_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_02 : ~halts (TM_from_str "1RB---_0LC1RF_0RB0LD_1LE0RA_1LC0RF_0RG1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0LB0RD_1RE0LA_1RC0LF_0LG1LE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_03 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RB_1LD0LE_1RC0LF_1LG1RD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LB_1RD0RE_1LC0RF_1RG1LD_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LB1LD_0LD1RA_1LF0RB_1LE0RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RB1RD_0RD1LA_1RF0LB_1RE0LG_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_0RB0RF_1LF0RG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_0LB0LF_1RF0LG_1RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0LF0LC_0RF0RA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_0RE0LE_0RF0RC_0LF0LA_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_07 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RC_1LE0LC_0LF1LF_0RG0LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LC_1RE0RC_0RF1RF_0LG0RE_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RC_0LE0RA_0LD0LF_1RG0LB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LC_0RE0LA_0RD0RF_1LG0RB_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_09 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1RC_1LE0RD_0LF1LF_0LC1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD1LC_1RE0LD_0RF1RF_0RC1RG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5590_10 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LF_1RE0RA_1LF1RF_1RC0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RF_1LE0LA_1RF1LF_1LC0RG_1RC0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_11 : ~halts (TM_from_str "1RB---_1LC0LB_0RF0LD_1RE0LA_0LB1RA_1RG0RC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LF0RD_1LE0RA_0RB1LA_1LG0LC_0LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_12 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RC_0RE1LF_1LB0RD_1RE0LB_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD0LC_0LE1RF_1RB0LD_1LE0RB_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_13 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LG_1RB0LF_0LC0RA_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1RE1RG_1LB0RF_0RC0LA_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_14 : ~halts (TM_from_str "1RB---_1LC1RB_1RA1LD_1RE1LG_0RE0RF_0LE1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LA1RD_1LE1RG_0LE0LF_0RE1RA_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_15 : ~halts (TM_from_str "1RB---_1LC1RD_0RF0LD_1RE1LF_1RB0RA_1RE0RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LF0RD_1LE1RF_1LB0LA_1LE0LG_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_16 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RB1RA_0LG0RE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_0LE1RF_0LB1LA_0RG0LE_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_17 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_0LB1LF_1RE0RB_1RB0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_0RB1RF_1LE0LB_1LB0RG_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_18 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1RE0RC_1LF0LG_0RD0LG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_1LE0LC_1RF0RG_0LD0RG_0LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_19 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LE1RD_1LF0RG_0RA1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LE_1RE1LD_1RF0LG_0LA1RG_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0LA0LE_1LF1LF_1LG0LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0RA0RE_1RF1RF_1RG0RD_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5590_21 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LD_1LE1RD_1RF0LE_0RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD0RD_1RE1LD_1LF0RE_0LG1LA_0RD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_22 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RD_1LE1RE_0LB0RE_1LG1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LD_1RE1LE_0RB0LE_1RG1RD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_23 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RB_1RC0LE_0RA0LF_1LB0LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LB_1LC0RE_0LA0RF_1RB0RG_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5590_24 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LG1RD_1LD1LE_1LA1LC_0RD1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0RG1LD_1RD1RE_1RA1RC_0LD1LB_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
