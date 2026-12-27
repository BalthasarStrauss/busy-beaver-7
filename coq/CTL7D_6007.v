(* CTL7D_6007.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6007) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_00 : ~halts (TM_from_str "1RB---_0LC0LF_0LD1LC_1LE0RD_1LA0LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0RD1RC_1RE0LD_1RA0RB_0LG0LF_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_01 : ~halts (TM_from_str "1RB---_0LC0LG_0LD1LB_0RE0RF_1RD0RA_1LC1RF_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0RD1RB_0LE0LF_1LD0LA_1RC1LF_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_02 : ~halts (TM_from_str "1RB---_0LC0RA_1LE1RD_1RC1RA_0RD0LF_0RB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1RE1LD_1LC1LA_0LD0RF_0LB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RD0LD_1LE0RE_1LF0LB_1RG1LA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD0RD_1RE0LE_1RF0RB_1LG1RA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LB_0LE0RA_1RD1LC_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RB_0RE0LA_1LD1RC_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0LE1LB_0RE0RA_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0RE1RB_0LE0LA_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_06 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0LB_1LE1RD_1RD1LF_1LC1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_0LD0RB_1RE1LD_1LD1RF_1RC1RG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6007_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0RF1LF_0RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0LF1RF_0LF0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_08 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RD_1LE1RD_1LF1LG_1LC1LD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LD_1RE1LD_1RF1RG_1RC1RD_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6007_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_1RE0LG_1RF0RE_1RC0RB_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_1LE0RG_1LF0LE_1LC0LB_1RC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_0RB0LE_1LE0LF_0LG1RF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RC1RA_0LB0RE_1RE0RF_0RG1LF_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_11 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0RE0RG_1LF0RC_0LF0RA_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD0LB_0LE0LG_1RF0LC_0RF0LA_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_0LE0RG_1LG0LF_1RA1RF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_0RE0LG_1RG0RF_1LA1LF_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_0LE1LE_1LG0LF_1RA1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_0RE1RE_1RG0RF_1LA1LA_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RB_0RE---_1LE0LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LB_0LE---_1RE0RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6007_15 : ~halts (TM_from_str "1RB---_0RC1LC_1LA1RD_1RA0LE_0LD1LF_0LG1LG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RA1LD_1LA0RE_0RD1RF_0RG1RG_0LG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_16 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LG_1LE0LC_0RF1LD_0RG1RF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1RG_1RE0RC_0LF1RD_0LG1LF_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_17 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_1LE0LD_0RF1LF_1LG0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_1RE0RD_0LF1RF_1RG0LB_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_18 : ~halts (TM_from_str "1RB---_1LB1RC_1RF0RD_0RE0LB_0RC1LE_1LG1LA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LF0LD_0LE0RB_0LC1RE_1RG1RA_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_19 : ~halts (TM_from_str "1RB---_1LC0LB_0LA1LD_0RE0LG_0RF1RE_1LB1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RA1RD_0LE0RG_0LF1LE_1RB1RD_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_20 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RF0RE_0RG1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LF0LE_0LG1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_21 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0RD_1LE1RD_1RG1LF_0LA1LB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE0LD_1RE1LD_1LG1RF_0RA1RB_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_22 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_0RE1RD_0LA0LC_1LB0LG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_0LE1LD_0RA0RC_1RB0RG_1RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_23 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE1LA_0LG0RC_1RE0RE_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0LE1RA_0RG0LC_1LE0LE_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6007_24 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0RD_0LG1LE_1RB0RE_0LC0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF0LD_0RG1RE_1LB0LE_0RC0RD_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
