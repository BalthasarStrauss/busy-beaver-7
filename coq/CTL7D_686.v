(* CTL7D_686.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 686) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LC_1RE0LD_1RA0RF_0RG---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1RC_1LE0RD_1LA0LF_0LG---_1LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_01 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RC1LE_1LD0LB_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1LF_1LC1RE_1RD0RB_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_02 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LD0RG_0RF1LE_0LC0LD_1RA0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RD0LG_0LF1RE_0RC0RD_1LA0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_03 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RA_1LF1LB_---1RF_0LG0RB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB0LA_1RF1RB_---1LF_0RG0LB_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_04 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB1LE_1LC0LB_0LF1RA_0LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB1RE_1RC0RB_0RF1LA_0RG0RA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_05 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB1RG_1RA0LB_0RF1LA_0LA1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB1LG_1LA0RB_0LF1RA_0RA1LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_686_06 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD1LC_1RA0LC_0RF1RF_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RD1RC_1LA0RC_0LF1LF_1LG1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_07 : ~halts (TM_from_str "1RB0RE_1RC1LE_0RD1RA_0LE1RF_1LB0LB_0RG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_0LD1LA_0RE1LF_1RB0RB_0LG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_08 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD1RF_1LB0LD_1RD0LB_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD1LF_1RB0RD_1LD0RB_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_09 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD0RG_0LE1LD_1LA1LD_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0RD0LG_0RE1RD_1RA1RD_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_10 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD0RG_0LE1LD_1LA1LD_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD0LG_0RE1RD_1RA1RD_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_11 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1RG_0LB0LA_1RB0RD_---1LD_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1LG_0RB0RA_1LB0LD_---1RD_1RA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_12 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD0RG_1LE1RA_0RA0LD_0LB1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD0LG_1RE1LA_0LA0RD_0RB1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_13 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RA_0LE---_1RG0LF_1LA1LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1LA_0RE---_1LG0RF_1RA1RB_1RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_14 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RF_1LA0LG_0LC1LD_0LE0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1LF_1RA0RG_0RC1RD_0RE0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_15 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0LB_0RD1RA_0LF1RB_1LF0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0RB_0LD1LA_0RF1LB_1RF0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_16 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RF_0RC0LA_1LF---_0LB0RD_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LF_0LC0RA_1RF---_0RB0LD_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_17 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RF_1RF1LE_1RG0LD_1LG---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LF_1LF1RE_1LG0RD_1RG---_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_18 : ~halts (TM_from_str "1RB0RE_1RC1RA_1RD---_1LA1LF_0RD0LF_0LG1RE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1LD---_1RA1RF_0LD0RF_0RG1LE_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_686_19 : ~halts (TM_from_str "1RB0RE_1RC1RA_1RD1LF_1LE0RD_1LA0LF_0LD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1LD1RF_1RE0LD_1RA0RF_0RD1RG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_20 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LA_0RB1LE_1LD1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RA_0LB1RE_1RD1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_21 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RG_1RA0LA_0LF0LF_0LD0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0LG_1LA0RA_0RF0RF_0RD0LC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_22 : ~halts (TM_from_str "1RB0RE_1RC1RB_1RD0RG_1LE1LD_---0LF_1LA1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1LD0LG_1RE1RD_---0RF_1RA1RF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_23 : ~halts (TM_from_str "1RB0RE_1RC1RB_1RD1LC_1RE1LE_1RF0LE_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1LD1RC_1LE1RE_1LF0RE_0RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_686_24 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD---_0RE1RA_1LE0LF_1LE0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD---_0LE1LA_1RE0RF_1RE0RG_1LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
