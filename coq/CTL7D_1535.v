(* CTL7D_1535.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1535) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LF0RA_1RE0RE_---1RC_1RC1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RF0LA_1LE0LE_---1LC_1LC1RG_0RA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1535_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RA_0LF0RB_1RC1LG_0LG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LA_0RF0LB_1LC1RG_0RG---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_1RB1RF_1RG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_1LB1LF_1LG0LB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1535_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_---1LD_0LE0LA_1RA0LF_1RG1LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---1RD_0RE0RA_1LA0RF_1LG1RG_0LE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LB_0LE---_1LA0RB_0RG0LB_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LA0RB_0RE---_1RA0LB_0LG0RB_1LE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_05 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RE1LD_0LC1LA_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1LE1RD_0RC1RA_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LA1RD_0LG0RE_1RF0LF_0RB1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RA1LD_0RG0LE_1LF0RF_0LB1RE_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RG0LC_1LF0LF_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LG0RC_1RF0RF_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_08 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RG1LA_0RE0LC_0RA1RF_0RC1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LG1RA_0LE0RC_0LA1LF_0LC1LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_09 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RD1RD_1LA0LA_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LD1LD_1RA0RA_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_10 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LB_1RB1LE_1LG0LF_---0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RB_1LB1RE_1RG0RF_---0LG_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LG0RA_1RE0LE_0RB1LF_---0LD_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RG0LA_1LE0RE_0LB1RF_---0RD_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RA1RA_1RC0LE_1LB0LD_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0LA1LA_1LC0RE_1RB0RD_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RC_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LC_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1535_14 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RD_0RC1LE_1RD0LF_1RA1LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---0LD_0LC1RE_1LD0RF_1LA1RF_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_15 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1LE_1RF0LC_0RD0LG_0RA1RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1RE_1LF0RC_0LD0RG_0LA1LE_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_16 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LD0RB_0LA1LE_1RG0RF_1LD1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RD0LB_0RA1RE_1LG0LF_1RD1LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_17 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RE_1RF0LA_1LA---_1RB1RG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RA1LE_1LF0RA_1RA---_1LB1LG_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_18 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RG_1LE0LA_---1LF_1LB1RB_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LG_1RE0RA_---1RF_1RB1LB_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_19 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RA_1RC1LE_1LB0LD_---0LG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LA_1LC1RE_1RB0RD_---0RG_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_20 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_0LG0LE_1LF0RG_0LB---_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_0RG0RE_1RF0LG_0RB---_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_21 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_0LA1LE_0RF1LA_---0LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_0RA1RE_0LF1RA_---0RA_0LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RE_1LA0LA_0RG0RD_0LD1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LE_1RA0RA_0LG0LD_0RD1LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_23 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LC1LA_1RE1LE_0LG0LC_1RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RC1RA_1LE1RE_0RG0RC_1LB1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1535_24 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RA_1RC1LE_1LG1LA_1RE0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LA_1LC1RE_1RG1RA_1LE0RE_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
