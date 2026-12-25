(* CTL7D_690.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 690) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_00 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RE1LD_1LE0LG_1RA0LB_1LG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0LE1RD_1RE0RG_1LA0RB_1RG0LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_01 : ~halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_0LB0LF_0RA0LE_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1RE1RD_0RB0RF_0LA0RE_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_02 : ~halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_1LE1RG_1LF0LC_0RD0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1RE1RD_1RE1LG_1RF0RC_0LD0RB_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_03 : ~halts (TM_from_str "1RB0RF_0LC1LC_0LD1LB_1RE0RG_1RD0RA_---1RD_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_0RD1RB_1LE0LG_1LD0LA_---1LD_0RC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_04 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1RC_1RA1LE_1LC0LD_0LE0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1RD1LC_1LA1RE_1RC0RD_0RE0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_05 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LB_1RE1LG_1LC0LA_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RB_1LE1RG_1RC0RA_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_06 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LE1LD_1LB0RA_1RD0RC_---1RG_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1RE1RD_1RB0LA_1LD0LC_---1LG_0RE0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_07 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RA0LD_0LE1LB_1LC0LG_0RC1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LA0RD_0RE1RB_1RC0RG_0LC1LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_690_08 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RF0RD_1LE0RE_1LC0LG_1LB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LF0LD_1RE0LE_1RC0RG_1RB0LA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_09 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LC_1RA0LB_1LA0RA_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RC_1LA0RB_1RA0LA_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_690_10 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RA1LD_1LB0LA_1LD1LA_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_1LA1RD_1RB0RA_1RD1RA_0LG1LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_690_11 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RA1LD_1LB0LE_1LD1LA_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_1LA1RD_1RB0RE_1RD1RA_0LG1LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_12 : ~halts (TM_from_str "1RB0RF_0LC1LF_0LE0LD_1LB1RG_1RD---_1LG0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_0RE0RD_1RB1LG_1LD---_1RG0LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_13 : ~halts (TM_from_str "1RB0RF_0LC1LF_0RF1LD_1RE0LG_1LA0LB_1RA0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_0LF1RD_1LE0RG_1RA0RB_1LA0RA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_14 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LE1LD_1LC0RB_0RF0LC_0RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_1RE1RD_1RC0LB_0LF0RC_0LG1LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_15 : ~halts (TM_from_str "1RB0RF_0LC1LG_0LD1RC_1LE1LB_1RA1LC_0RA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_0RD1LC_1RE1RB_1LA1RC_0LA0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_16 : ~halts (TM_from_str "1RB0RF_0LC1RA_0RB1LD_1RB1LE_1LA1LF_1LC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0LB1RD_1LB1RE_1RA1RF_1RC0RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_17 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_0RE1LE_1RA0LF_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RB1RD_0LE1RE_1LA0RF_0RD1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_690_18 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0LD_1LC1LC_1LA0LC_1RF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RE0RD_1RC1RC_1RA0RC_1LF1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_690_19 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0RD_1LB0LF_1LF---_0RG0LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RE0LD_1RB0RF_1RF---_0LG0RD_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_20 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LG0RD_1RE0LF_1RF---_0RB0LD_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RG0LD_1LE0RF_1LF---_0LB0RD_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_21 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RE0LD_1LC1LD_---1RB_0RG1RF_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LE0RD_1RC1RD_---1LB_0LG1LF_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_22 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RE1LD_0RE1LC_1LD1LB_0RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LE1RD_0LE1RC_1RD1RB_0LG1RF_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_23 : ~halts (TM_from_str "1RB0RF_0LC1RB_---1RD_1LE1LG_1RA1LD_1LF1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_---1LD_1RE1RG_1LA1RD_1RF1LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_690_24 : ~halts (TM_from_str "1RB0RF_0LC1RB_1LE0LD_1LB1LD_0RF1LG_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_1RE0RD_1RB1RD_0LF1RG_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
