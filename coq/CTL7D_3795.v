(* CTL7D_3795.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3795) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LB_0RE1LG_1RB1LA_1LB0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RB_0LE1RG_1LB1RA_1RB0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_01 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1LD0RE_1LC1RA_---0LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1RD0LE_1RC1LA_---0RG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_02 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RD_1LG1LE_1RF0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0LD_1RG1RE_1LF0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3795_03 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1LF1LE_0RA1LD_1LA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LF_1RF1RE_0LA1RD_1RA0LD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_04 : ~halts (TM_from_str "1RB1LC_1RC1LE_1RD---_0LB1RF_1RE1LD_1LG0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1LD---_0RB1LF_1LE1RD_1RG0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_05 : ~halts (TM_from_str "1RB1LC_1RC1LE_1RD1RG_1LB0RE_1LF0LB_0LG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1LD1LG_1RB0LE_1RF0RB_0RG---_1RA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_06 : ~halts (TM_from_str "1RB1LC_1RC1RD_1RD0LB_1LE0RA_0LG0LF_1LC0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1LD0RB_1RE0LA_0RG0RF_1RC0RE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_1RB0LC_1RF0RG_0LG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_1LB0RC_1LF0LG_0RG---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LA1LG_0RF0RB_0LB1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RA1RG_0LF0LB_0RB1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3795_09 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RA_0RG1LE_0LF0RD_1RA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD0LA_0LG1RE_0RF0LD_1LA1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_10 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RB1LC_1RE1LB_1LC1RF_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1LB1RC_1LE1RB_1RC1LF_0LG1LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_11 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RE0LD_1LC0LF_1LA0RF_1RE0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1LE0RD_1RC0RF_1RA0LF_1LE0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_12 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE0LE_0LG0RF_0LB1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE0RE_0RG0LF_0RB1LC_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_13 : ~halts (TM_from_str "1RB1LD_0LC1LC_1RA1LC_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RC_1LA1RC_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_14 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RE_0LE0LA_1RC0RF_1LD0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LE_0RE0RA_1LC0LF_1RD0LG_1LA1LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_15 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RD_1LE0LA_1LA1LF_1LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0LD_1RE0RA_1RA1RF_1RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3795_16 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD1RB_1RE1LA_1LF1RG_---1RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD1LB_1LE1RA_1RF1LG_---1LA_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_17 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1LA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1RA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_18 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RB_1LE1LD_---0LF_1RA0LF_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LB_1RE1RD_---0RF_1LA0RF_0LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_19 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LG0LA_1LE0LC_1RF0LD_0RB0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0RG0RA_1RE0RC_1LF0RD_0LB0LE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_20 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RG1LD_0RE1LF_1LE1RA_1RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LG1RD_0LE1RF_1RE1LA_1LG0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_21 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RG0LD_1RA0LA_1RC0RF_1RC---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LG0RD_1LA0RA_1LC0LF_1LC---_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_22 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1LA_0LE0LC_1RF1RG_0RG---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1RA_0RE0RC_1LF1LG_0LG---_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3795_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0LD_1RA1LF_0LB0RG_1LA1LB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0RD_1LA1RF_0RB0LG_1RA1RB_1LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3795_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_---0RE_0LF1LE_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_---0LE_0RF1RE_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
