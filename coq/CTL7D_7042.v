(* CTL7D_7042.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7042) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_00 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE1LG_1RA0LF_1LC1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE1RG_1LA0RF_1RC1LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7042_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD0LC_1LE---_1LA1RG_0RC0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD0RC_1RE---_1RA1LG_0LC0LG_1RD1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB1RD_1RF1LG_0RB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD0LE_1RB1LD_1LF1RG_0LB1LE_---0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RG_1LE1LA_1LF0RC_0RC---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LG_1RE1RA_1RF0LC_0LC---_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD1RG_1RE1LF_1RF---_1LA1LB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD1LG_1LE1RF_1LF---_1RA1RB_0LA0RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RB_1LE1RE_1LA1LF_---1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0LD0LB_1RE1LE_1RA1RF_---1LG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_06 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RF1LD_1LA0LD_0RG1LB_1RF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LF1RD_1RA0RD_0LG1RB_1LF0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_1RE1LG_1LF1RE_---1RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_1LE1RG_1RF1LE_---1LB_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RG0LD_1RE1RF_1LA1RC_0RE---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LG0RD_1LE1LF_1RA1LC_0LE---_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1LE---_1RF1LD_1LA1LC_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0LG_1RE---_1LF1RD_1RA1RC_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7042_10 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RA1RD_0LE---_0LC1LE_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0LA1LD_0RE---_0RC1RE_0LG1LF_1LC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_0RE0RG_1LF1RC_0LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LC_0LE0LG_1RF1LC_0RA1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_12 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_0RE1RA_1RF0LB_1LA0RD_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD---_0LE1LA_1LF0RB_1RA0LD_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LC_1RE1LG_---1RF_0RA1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RC_1LE1RG_---1LF_0LA1LE_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_---1RE_1RF0LD_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_---1LE_1LF0RD_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_15 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LD0RD_---1RE_1RF0LF_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RD0LD_---1LE_1LF0RF_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7042_16 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_1LA---_1LE0RB_1RC1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA0RD_1RA---_1RE0LB_1LC1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_17 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1LD1RE_1RG1LA_0LA0RC_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1RD1LE_1LG1RA_0RA0LC_0LC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_18 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1LF_1LA1RD_1LB1LA_1LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1RF_1RA1LD_1RB1RA_1RG0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7042_19 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1LE1RA_0LA1LD_0RE1RC_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1RE1LA_0RA1RD_0LE1LC_0LG1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_20 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LA_0RE---_0RG1RF_0RF1RE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1RA_0LE---_0LG1LF_0LF1LE_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_21 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_1RF---_1LB0LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_1LF---_1RB0RG_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7042_22 : ~halts (TM_from_str "1RB0LG_1LC1LC_---0LD_1LE0RF_1RF0LE_1LA0RD_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_---0RD_1RE0LF_1LF0RE_1RA0LD_1LB1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_23 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1RC_0LF0RE_---0RF_1LA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1LC_0RF0LE_---0LF_1RA0RF_0LC0RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7042_24 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LC1RD_---1RE_1LF1RC_1LG1RF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RC1LD_---1LE_1RF1LC_1RG1LF_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
