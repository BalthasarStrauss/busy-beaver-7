(* CTL7D_3313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RD1LD_1RA0LF_0RG1RF_1RD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LD1RD_1LA0RF_0LG1LF_1LD0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LB0RE_1RD1RF_1RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RB0LE_1LD1LF_1LE0LA_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB1LC_1RF0RC_1LG0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB1RC_1LF0LC_1RG0LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RC0LD_1LE0LF_1RA1LE_1LC0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LC0RD_1RE0RF_1LA1RE_1RC0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LE1RD_---0LE_1RF0LF_1RG1LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RE1LD_---0RE_1LF0RF_1LG1RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_06 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LB_1RF0RE_1RA1LD_---0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LD0RB_1LF0LE_1LA1RD_---0LG_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_1LE1RD_1RF0LE_0RA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_1RE1LD_1LF0RE_0LA1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_1RB0LF_0LE0RC_---0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RC_1LB0RF_0RE0LC_---0RG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LE1LD_0LC0LC_0LF1RF_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1RE1RD_0RC0RC_0RF1LF_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1LD_1RA0RG_1RB1LE_0LE1RD_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_---1RD_1LA0LG_1LB1RE_0RE1LD_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LC_0RA---_0LF1RE_0RG0RG_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LD0RC_0LA---_0RF1LE_0LG0LG_1RG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_12 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LC_1RD1LE_1LC1RF_1RG1LG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RC_1LD1RE_1RC1LF_1LG1RG_1LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_13 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_1RF1LE_0LF0LE_0RC1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_1LF1RE_0RF0RE_0LC1RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_14 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_1RG1LE_0LF0LE_1RG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_1LG1RE_0RF0RE_1LG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_15 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1LE0RA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_1RE0LA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_16 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RD_1RG0LE_1RD0LF_1LC1LE_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LD_1LG0RE_1LD0RF_1RC1RE_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_17 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RB_---1RE_0LF1LE_1RA0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LB_---1LE_0RF1RE_1LA0RG_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3313_18 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0LC_1RA0LC_1RF---_0RG0RD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD0RC_1LA0RC_1LF---_0LG0LD_1RF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_19 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0LA_1LA1LD_1RG0LF_1LC0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD0RA_1RA1RD_1LG0RF_1RC0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_20 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD---_1LG0LA_1RF0LF_1RD1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD---_1RG0RA_1LF0RF_1LD1RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_21 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB1RC_1RA0LB_0LB0RF_---1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB1LC_1LA0RB_0RB0LF_---1LG_0LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_22 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RG_1RA0LA_0LF---_0LD1RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0LG_1LA0RA_0RF---_0RD1LF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_23 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD1RB_0LE1LD_1RF0LE_1RA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD1LB_0RE1RD_1LF0RE_1LA0LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3313_24 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD---_0LE1LD_1RA0LF_1LE0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD---_0RE1RD_1LA0RF_1RE0LG_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
