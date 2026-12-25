(* CTL7D_070.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 70) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_00 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LG_1LE1RG_1RA0RG_1LG1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RG_1RE1LG_1LA0LG_1RG1RF_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1LG_1RE1LD_0RA1RF_0LC1RE_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD1RG_1LE1RD_0LA1LF_0RC1LE_0LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_070_02 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RD_1LE1LF_0LF0LD_0LG1RA_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LD_1RE1RF_0RF0RD_0RG1LA_1LG0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_03 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RF_0RG1LF_0LE0RA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE0LF_0LG1RF_0RE0LA_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_04 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RF_0RG1LF_0LE0RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE0LF_0LG1RF_0RE0LA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RF_1RB1LF_0LE0RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1RE0LF_1LB1RF_0RE0LA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RA_1RE0RD_1RF0LA_1LE1LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LA_1LE0LD_1LF0RA_1RE1RG_0RE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_07 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG0LC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG0RC_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_08 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1LA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1RA_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_09 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_10 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1RE_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1LE_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_11 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1LF_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_12 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1RF_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1LF_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_13 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RE_1LB0RE_1LA1RB_0LG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LE_1RB0LE_1RA1LB_0RG1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_14 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0LC_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0RC_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_15 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RB_1RF---_1LA1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LB_1LF---_1RA1LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_16 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RC_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LC_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_17 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RC_1RF---_1LA1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LC_1LF---_1RA1LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_18 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RG_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LG_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_19 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1LA_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1RA_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_20 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RA_1RF---_1LA1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LA_1LF---_1RA1LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_21 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RC_1LD---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LC_1RD---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_22 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RE_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LE_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_23 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RG_1LA1LE_1RA0LD_1LD1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LG_1RA1RE_1LA0RD_1RD1RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_24 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RA_1LB1RF_1LA1LB_1LG---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LA_1RB1LF_1RA1RB_1RG---_0RB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
