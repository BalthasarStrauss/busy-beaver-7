(* CTL7D_2179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RD0LB_1RA0LE_1LF---_0LG1LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_0LD0RB_1LA0RE_1RF---_0RG1RE_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LC1LE_0LF0LC_---1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_1RC1RE_0RF0RC_---1RG_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE1LD_1RA0LD_0RF1RD_1LE1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LE1RD_1LA0RD_0LF1LD_1RE1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_03 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RB0LD_1RA0LE_0LG1LF_0RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LB0RD_1LA0RE_0RG1RF_0LA0RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD0RA_0LE0RE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD0LA_0RE0LE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD1RA_1LE0RE_1LA0LB_0RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD1LA_1RE0LE_1RA0RB_0LG0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_06 : ~halts (TM_from_str "1RB0RC_1RC---_1LC1LD_1RF0LE_0LD1LC_0LF1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RC1RD_1LF0RE_0RD1RC_0RF1LG_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_07 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_08 : ~halts (TM_from_str "1RB0RC_1RC0LB_0LD1RA_1LG1LE_1RG0LF_0LB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_0RD1LA_1RG1RE_1LG0RF_0RB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_09 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD1RE_1LA0LC_1LD0RA_1LD1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD1LE_1RA0RC_1RD0LA_1RD1LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_10 : ~halts (TM_from_str "1RB0RD_0LC1LA_0LD1LC_1RE0LE_1RF0LG_1RB0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RA_0RD1RC_1LE0RE_1LF0RG_1LB0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_11 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1LA_1LG1LB_0RF0LD_1LB1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LE1RA_1RG1RB_0LF0RD_1RB1LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_12 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LG_0RE0LD_1LC1RF_1RE1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RG_0LE0RD_1RC1LF_1LE1LG_0LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_13 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LG_0RE1LF_1LC0RF_0LC1LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RG_0LE1RF_1RC0LF_0RC1RF_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RG_1RD0RE_1LE0LF_0LD1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LG_1LD0LE_1RE0RF_0RD1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_15 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RG_1LE0LD_0RF0LC_1RE1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1LG_1RE0RD_0LF0RC_1LE1LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2179_16 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LG_1RE0RC_1LG0RF_1RA---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1LD0RG_1LE0LC_1RG0LF_1LA---_1RC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_17 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RA_0RE0LA_1RF1RB_1LG0LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LA_0LE0RA_1LF1LB_1RG0RF_0LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_18 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RA_1LE1RC_1LF0LG_0RD0LE_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LA_1RE1LC_1RF0RG_0LD0RE_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2179_19 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE0RF_1RA0RC_1LG0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RB_1LE0LF_1LA0LC_1RG0LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_20 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LG1LD_1RA0LE_1RF0LF_1RD1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RG1RD_1LA0RE_1LF0RF_1LD1RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_21 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0RD_0LE1LD_1RF0LF_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0LD_0RE1RD_1LF0RF_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_22 : ~halts (TM_from_str "1RB0RD_1LC1RB_---1RA_1LE0RG_1LF0LD_1LA0RE_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---1LA_1RE0LG_1RF0RD_1RA0LE_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_23 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF---_0RG1RC_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF---_0LG1LC_0RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2179_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LG1LD_1LE0LB_1RF1RC_---0RA_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RG1RD_1RE0RB_1LF1LC_---0LA_0RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
