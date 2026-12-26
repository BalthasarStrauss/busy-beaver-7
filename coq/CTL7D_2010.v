(* CTL7D_2010.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2010) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1LA0LF_1RF0RB_1LD0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1RA0RF_1LF0LB_1RD0RG_0RF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_1RE0LD_1LF1RE_0RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_1LE0RD_1RF1LE_0LG1RA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2010_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LA_1LB1RE_0LF1RF_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1LB0RA_1RB1LE_0RF1LF_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2010_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0LA_0RE0LB_1LB0RF_0RG1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD0RA_0LE0RB_1RB0LF_0LG1RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LA_1RE0LC_---1RF_0RG0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RA_1LE0RC_---1LF_0LG0RG_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LG_---1LB_1RB1RF_0RE1RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD1RG_---1RB_1LB1LF_0LE1LB_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LF1RA_1RA0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RF1LA_1LA0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA1LD_1LB0RE_1RG0RF_---0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA1RD_1RB0LE_1LG0LF_---0RG_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RA0RD_1RC0LE_1LD0LF_1LG1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LA0LD_1LC0RE_1RD0RF_1RG1RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA1LD_1LE---_0LC1LE_0RG1LF_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA1RD_1RE---_0RC1RE_0LG1RF_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_1LE1LA_1LA0RC_1LD1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_1RE1RA_1RA0LC_1RD1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG1LD_1LE0LA_1LA1RE_0LE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG1RD_1RE0RA_1RA1LE_0RE1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2010_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RE1RD_0LE1LE_1LD0LF_1LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0LE1LD_0RE1RE_1RD0RF_1RA1RG_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RE0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LE0LA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_14 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_15 : ~halts (TM_from_str "1RB1LC_1RC0LC_1RD0LB_1RE0RF_1LA0RC_1RG1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1LD0RB_1LE0LF_1RA0LC_1LG1LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_16 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD1RF_1LE0LD_0LA1LF_1LB0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD1LF_1RE0RD_0RA1RF_1RB0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_17 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD1RB_0LG1LE_1LA0LF_0LE0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD1LB_0RG1RE_1RA0RF_0RE0LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_18 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1RF_1LA0LD_1RA0RG_0RD0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD1LF_1RA0RD_1LA0LG_0LD0LC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2010_19 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1LF1LE_0RA1LD_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LF_1RF1RE_0LA1RD_1RA0RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2010_20 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LA1RD_---0LE_0LB0LF_1LG1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RA1LD_---0RE_0RB0RF_1RG1LG_0LA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_21 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LF_1LE0RA_1RF0LC_0LD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RF_1RE0LA_1LF0RC_0RD0RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_22 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_1RB0LC_1RF0RG_0RC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_1LB0RC_1LF0LG_0LC---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_23 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RA_1LF0LC_1LC0LG_1RB1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LA_1RF0RC_1RC0RG_1LB1RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2010_24 : ~halts (TM_from_str "1RB1LD_0LC---_0RE1LD_1LE0LA_1RF0LD_0RA1RG_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LE1RD_1RE0RA_1LF0RD_0LA1LG_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
