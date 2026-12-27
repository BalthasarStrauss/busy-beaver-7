(* CTL7D_2602.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2602) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LF_1RE1RC_1LF0RA_1RC0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1RF_1LE1LC_1RF0LA_1LC0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_01 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LD1RD_---1RE_1LA0RF_1LG1RA_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1RD1LD_---1LE_1RA0LF_1RG1LA_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_02 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RD1LC_1RA1LE_---0LF_0RB0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_1LD1RC_1LA1RE_---0RF_0LB0RD_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_03 : ~halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1LD1RE_---0RF_1LG0RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0RF1LD_1RD1LE_---0LF_1RG0LA_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2602_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD1LC_1RB1LE_0LA0LF_---0RG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD1RC_1LB1RE_0RA0RF_---0LG_1LG0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LG1RD_1RE1RF_0LF---_1LF0RC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RG1LD_1LE1LF_0RF---_1RF0LC_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_1RE1LA_1LF0LF_1RD0RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_1LE1RA_1RF0RF_1LD0LC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_07 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1RC_1LA1RA_---1RF_1RD1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD1LC_1RA1LA_---1LF_1LD1RG_0RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LA_1RE---_1LA1LE_1RG0RE_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0RA_1LE---_1RA1RE_1LG0LE_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE---_1LF1LC_0LA1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LA_0RE---_1RF1RC_0RA1RA_0LC1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0RA_1LE0LA_0RC1LF_0LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RD0LA_1RE0RA_0LC1RF_0RG---_1LC0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_11 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD---_1RE0RA_0RC0RF_1LG0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD---_1LE0LA_0LC0LF_1RG0LD_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_12 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RB_0RE---_1RF1LA_0LA1LE_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1LB_0LE---_1LF1RA_0RA1RE_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC1LD_0LE---_1LA1LE_1RE0RA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC1RD_0RE---_1RA1RE_1LE0LA_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2602_15 : ~halts (TM_from_str "1RB0LG_1LB0RC_0LD1LA_1RE---_0RF1LC_1LD1RB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_0RD1RA_1LE---_0LF1RC_1RD1LB_1RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_16 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RD0LD_1RE1LA_0RF---_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_0LD0RD_1LE1RA_0LF---_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_17 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RF0LD_1RE---_1RF0LC_1LA0RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LF0RD_1LE---_1LF0RC_1RA0LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_18 : ~halts (TM_from_str "1RB0LG_1LC0LB_0LD0LB_1RE0LG_0RF---_0RG1RE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_0RD0RB_1LE0RG_0LF---_0LG1LE_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1RC_1LG1LE_---0RF_1LF0LD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1LC_1RG1RE_---0LF_1RF0RD_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0RD_---1RE_0RF0RC_1LG0RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0LD_---1LE_0LF0LC_1RG0LA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_0LC0LC_1RF0LA_0LD0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RE1RD_0RC0RC_1LF0RA_0RD0LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_22 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_1RB0LF_1LB0RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_---1LE_1LB0RF_1RB0LB_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2602_23 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0LD_0RB1LA_1LF0RB_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE0RD_0LB1RA_1RF0LB_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2602_24 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF0RB_1LE1LA_0RC---_1LA1LF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF0LB_1RE1RA_0LC---_1RA1RF_1RC0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
