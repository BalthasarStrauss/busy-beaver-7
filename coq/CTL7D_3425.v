(* CTL7D_3425.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3425) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0LG0RE_0LC1LF_0LD1LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0RG0LE_0RC1RF_0RD1RD_1LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LE0LD_1LF1LE_0RG0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1RE0RD_1RF1RE_0LG0RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RG_1LE1LB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LG_1RE1RB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_03 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1RC_1LE1LG_1LF0RB_0LA0LD_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD1LC_1RE1RG_1RF0LB_0RA0RD_0RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_05 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1LA1LD_0LF0RB_1RG0LB_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1RA1RD_0RF0LB_1LG0RB_0LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_06 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LF_1RG0RE_1RB1LF_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RF_1LG0LE_1LB1RF_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_07 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RE_0LE0LD_1RF1LD_0RC0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LE_0RE0RD_1LF1RD_0LC0LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RA_1RE0RF_1LF0RB_1RG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LA_1LE0LF_1RF0LB_1LG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LG_0LE0LD_0RF1LC_1RF0RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RG_0RE0RD_0LF1RC_1LF0LG_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RG1RA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LG1LA_0RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1RB0LD_0RG1RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1LB0RD_0LG1LA_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_12 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RE_0RB0LD_0RA1LF_0LG1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LE_0LB0RD_0LA1RF_0RG1RF_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LC0LD_1LE1RA_1RG0LF_1RE0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RC0RD_1RE1LA_1LG0RF_1LE0RE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LC0RB_1LE0RE_1LG0LF_0LE0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RC0LB_1RE0LE_1RG0RF_0RE0RA_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LF0LE_0LC0LB_1RB1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RF0RE_0RC0RB_1LB1RD_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_16 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RB0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LB0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_17 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LB0LG_1RA1LF_1LG1LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LB_1RB0RG_1LA1RF_1RG1RC_1RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RE_0LG0LE_1RG0LF_1LE0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LE_0RG0RE_1LG0RF_1RE0RE_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LC_0LA1LE_1LG1LA_0RB0RF_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1RC_0RA1RE_1RG1RA_0LB0LF_0LG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RD_1RA0LE_0LD1LF_0RF0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LD_1LA0RE_0RD1RF_0LF0RD_1LG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_21 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_22 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3425_23 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3425_24 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD1LC_1RE1RB_1LC1RF_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD1RC_1LE1LB_1RC1LF_---1LG_0LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
