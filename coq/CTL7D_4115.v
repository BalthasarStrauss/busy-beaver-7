(* CTL7D_4115.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4115) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4115_00 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RB_0LF0LE_0LD0LE_1RF0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LB_0RF0RE_0RD0RE_1LF0LG_0LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_01 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_1RE0LD_0RC1LB_1LD0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LF_1LE0RD_0LC1RB_1RD0LG_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_02 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1RG0LE_1LB1LF_1LD1LA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LG_1LG0RE_1RB1RF_1RD1RA_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_03 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_0LB1LB_1RF0RE_0LD0RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_0RB1RB_1LF0LE_0RD0LG_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_04 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG0LD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG0RD_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_05 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LD_1LE0RE_0LF1LF_1RG0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RD_1RE0LE_0RF1RF_1LG0RE_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1RE0RD_1LB1RA_1LB0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1LE0LD_1RB1LA_1RB0RG_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_0RE0RA_1LF1LC_1LG0LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LG_0LE0LA_1RF1RC_1RG0RE_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_09 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_0LE1LB_0LA1LE_---1LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RF_0RE1RB_0RA1RE_---1RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF0LG_1RA0LF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_0RF0RG_1LA0RF_1RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_1RB0LE_0LC1LC_0RA1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_1LB0RE_0RC1RC_0LA1LG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RF1LE_1RB0LF_1RA0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LF1RE_1LB0RF_1LA0RE_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LD_1LE0LC_1RF0LD_0LG0RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RD_1RE0RC_1LF0RD_0RG0LE_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1LE0RF_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RG_1RE0LF_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_15 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RG_1RE0RA_1LF1LE_0LG0LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LG_1LE0LA_1RF1RE_0RG0RF_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_16 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_17 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_0LE0LF_1LD1LB_1RB0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LC_0RE0RF_1RD1RB_1LB0RG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_18 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RF_1LE0LG_0LA0RB_1LG0RE_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LF_1RE0RG_0RA0LB_1RG0LE_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_19 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LG_0RE0LA_1LF0RF_1LA1LF_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RG_0LE0RA_1RF0LF_1RA1RF_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_20 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4115_21 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RG_0LD0LE_1RD1LF_1LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LG_0RD0RE_1LD1RF_1RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_1RF0LE_0LD1RC_1LG1RF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_1LF0RE_0RD1LC_1RG1LF_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RB_1LE0LD_0LF0LE_0LG1RA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LB_1RE0RD_0RF0RE_0RG1LA_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4115_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RE_1RG1LE_0LD0RF_1RA0LE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LE_1LG1RE_0RD0LF_1LA0RE_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
