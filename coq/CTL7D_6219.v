(* CTL7D_6219.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6219) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_00 : ~halts (TM_from_str "1RB---_0LC0LA_1RE0LD_0LE0RF_0RF1LB_1RG1RE_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1LE0RD_0RE0LF_0LF1RB_1LG1LE_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_01 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RC_1RE1RF_1LB1LE_1LE1LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LC_1LE1LF_1RB1RE_1RE1RG_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_02 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RC_1LE0RD_1LF---_1LG0LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LC_1RE0LD_1RF---_1RG0RB_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RE_1LB0LC_0RF0LA_1LG1RC_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LE_1RB0RC_0LF0RA_1RG1LC_1RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6219_04 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LG_1LE1RF_0LE1RC_0LG1RC_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RG_1RE1LF_0RE1LC_0RG1LC_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE0RF_0LC0LA_1RG0LD_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE0LF_0RC0RA_1LG0RD_0RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RD_1LE0LF_1RD1LF_1LG0RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LD_1RE0RF_1LD1RF_1RG0LA_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD---_0LD1RA_0RF0RE_1RG0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD---_0RD1LA_0LF0LE_1LG0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_08 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1LA_1LB0RF_1LF0RB_0RE1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD1RA_1RB0LF_1RF0LB_0LE1RG_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_09 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1LB0RE_1RF0LA_1LG1RD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1RB0LE_1LF0RA_1RG1LD_1RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB0RD_1LF0RG_0LC0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB0LD_1RF0LG_0RC0LG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_0RE0RB_0RF1LB_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RE_0LE0LB_0LF1RB_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RF_0RA0LE_1LG0LD_1RB0RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LF_0LA0RE_1RG0RD_1LB0LD_0RD1RB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_1LF1LE_1RA0LF_0LG1LC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RB_1RF1RE_1LA0RF_0RG1RC_0RE0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LC0LD_0LD1RA_0RF0RE_0RG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RC0RD_0RD1LA_0LF0LE_0LG0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_15 : ~halts (TM_from_str "1RB---_1RC1LF_1LD---_1LD0LE_0LE1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD---_1RD0RE_0RE1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_16 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RC_1LG0LE_1RA0LF_0RB0RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LC_1RG0RE_1LA0RF_0LB0LA_0RD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_17 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD1LF_1LA0RE_0RC0RG_1LE---_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD1RF_1RA0LE_0LC0LG_1RE---_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6219_18 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LG1LD_0RE1RG_0LF0RF_1LG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RG1RD_0LE1LG_0RF0LF_1RG---_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_19 : ~halts (TM_from_str "1RB0LB_1LC0RA_---0LD_1LE1RA_1RF1LB_0LA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_---0RD_1RE1LA_1LF1RB_0RA1LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_20 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1RG_1LE0LF_0RC0LF_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1LG_1RE0RF_0LC0RF_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_21 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1LE_0LD1RA_1LF---_1LG0RB_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1RE_0RD1LA_1RF---_1RG0LB_1RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_22 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RA0RG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_23 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LG1LB_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF1LB_0RG1RB_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6219_24 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1RD_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0RE1LD_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
