(* CTL7D_395.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 395) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_00 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_01 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_02 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD---_1RE0RE_1LA1RB_0LG1RF_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD---_1LE0LE_1RA1LB_0RG1LF_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_03 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD0LC_1RE0RE_1LA1RB_0LG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD0RC_1LE0LE_1RA1LB_0RG1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_04 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RE_1LB0RE_1LA1RB_0LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LE_1RB0LE_1RA1LB_0RG0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_05 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RE_1LB0RE_1LA1RB_0LG1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LE_1RB0LE_1RA1LB_0RG1RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_06 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RE_1LB0RE_1LA1RB_0LG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LE_1RB0LE_1RA1LB_0RG1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_07 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RE_1RE0RE_1LA1RB_0LG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LE_1LE0LE_1RA1LB_0RG1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_08 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1LC1RE_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1RC1LE_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_09 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0LE_1RF---_1LA0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0RE_1LF---_1RA0LG_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_10 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RB_1RF---_1LA0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LB_1LF---_1RA0LG_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_11 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RB_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LB_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_12 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RC_1RF---_1LA0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LC_1LF---_1RA0LG_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_13 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE0RG_1RF---_1LA1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE0LG_1LF---_1RA1LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_14 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RA_1RF---_1LA0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LA_1LF---_1RA0LG_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_15 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RA_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LA_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_16 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RC_1LD---_1LA0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LC_1RD---_1RA0LG_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_17 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RF_1RE1RC_1RF---_1LA1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LF_1LE1LC_1LF---_1RA1LG_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_18 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RF1LB_---1RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LF1RB_---1LG_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_19 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RA_1LE---_0RA0LA_0LG1LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LA_1RE---_0LA0RA_0RG1RA_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_20 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RF_1LE1RA_0LA1LE_1RD0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LF_1RE1LA_0RA1RE_1LD0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_395_21 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RE_1LB1LG_1LA0RB_1LD1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LE_1RB1RG_1RA0LB_1RD1LD_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_22 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA1RG_1LG1RE_1LF---_0RD0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RA1LG_1RG1LE_1RF---_0LD0RA_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_23 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LC1LA_---0RE_1RA1LE_0LG0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RC1RA_---0LE_1LA1RE_0RG0RE_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_395_24 : ~halts (TM_from_str "1RB0LF_0RC0LE_0LC0RD_0LE0RA_1LA1RA_1LG0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0RC0LD_0RE0LA_1RA1LA_1RG0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
