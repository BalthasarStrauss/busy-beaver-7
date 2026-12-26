(* CTL7D_2078.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2078) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_00 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RC_1LB0RG_0LF0LG_1LD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LC_1RB0LG_0RF0RG_1RD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_0RD1RC_1LE0LA_1LA0LD_---1LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_0LD1LC_1RE0RA_1RA0RD_---1RG_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_1LF0LG_0LD1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_1RF0RG_0RD1RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1LC_1LA0LB_1LF0LG_---1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1RC_1RA0RB_1RF0RG_---1LA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_1RA0LD_1LC0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_1LA0RD_1RC0LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_05 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RE1LD_0LC1LC_0RF1LB_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LE1RD_0RC1RC_0LF1RB_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_06 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RG0LD_1RA1LD_0RG0LF_1RE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1LG0RD_1LA1RD_0LG0RF_1LE1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_07 : ~halts (TM_from_str "1RB1LE_1LC---_0RF0RD_0RA0LE_1RC0LG_1LG1RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF0LD_0LA0RE_1LC0RG_1RG1LC_1RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_08 : ~halts (TM_from_str "1RB1LE_1LC---_1LA0RD_1RC1LD_1LF0LG_---1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RA0LD_1LC1RD_1RF0RG_---1LA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0LE1LF_1LG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0RE1RF_1RG0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2078_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LE1LA_0RG0RB_0LF---_0LA0RD_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RE1RA_0LG0LB_0RF---_0RA0LD_0RB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1LA1LG_1RF0LG_1RB0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1RA1RG_1LF0RG_1LB0LE_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD1LC_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD1RC_1RA0LC_1RF0RG_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_13 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LC_1LA1RE_1RD1RF_0RC1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD0RC_1RA1LE_1LD1LF_0LC1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_15 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LG_0LD1RE_1LF0RF_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RG_0RD1LE_1RF0LF_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_16 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LF_1LE1LD_1RF0LC_1LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RF_1RE1RD_1LF0RC_1RG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_17 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1RE_1LB1LD_0LE1RF_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1LE_1RB1RD_0RE1LF_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_18 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RG_1LE1LB_1LF---_0RD1LG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD0LG_1RE1RB_1RF---_0LD1RG_0RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_19 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RA_1LE0LD_1RF1LG_0RB1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD1LA_1RE0RD_1LF1RG_0LB1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_20 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RF_1LE0RB_1LG0LA_1LD---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LF_1RE0LB_1RG0RA_1RD---_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_21 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RG_1LA1RF_1LC0LB_0RC1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LG_1RA1LF_1RC0RB_0LC1LF_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_22 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0LG_1LE0RC_0LB1LA_---0LA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0RG_1RE0LC_0RB1RA_---0RA_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2078_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0LF_1LE0RB_1RB1RC_0LG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0RF_1RE0LB_1LB1LC_0RG1RC_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2078_24 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RE0RA_0LA0LD_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RF_1LE0LA_0RA0RD_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
