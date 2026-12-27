(* CTL7D_3542.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3542) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_---0LD_1LE0LG_1RF0LB_1RA0RE_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_---0RD_1RE0RG_1LF0RB_1LA0LE_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RG0LD_0LE0LC_0LF0RC_1RF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LG0RD_0RE0RC_0RF0LC_1LF0LC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3542_02 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LD0RB_0LA1LE_1LG1LF_1LD0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1RD0LB_0RA1RE_1RG1RF_1RD0RD_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_03 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LD0RC_0RA1LE_0LA0LF_0LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RD0LC_0LA1RE_0RA0RF_0RB0RF_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_04 : ~halts (TM_from_str "1RB0RD_1RC0LG_1RD1RA_1LE1RA_0LF0LA_1LB0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1LD1LA_1RE1LA_0RF0RA_1RB0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD---_0LA1LE_1RG0LF_0LE0LA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD---_0RA1RE_1LG0RF_0RE0RA_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_06 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD1RG_1RA0LE_1LD0LF_1LE1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD1LG_1LA0RE_1RD0RF_1RE1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_07 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LB---_0RE1RA_1RF1LF_1LG1LD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_0RB---_0LE1LA_1LF1RF_1RG1RD_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_08 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RE0LD_1LC0LD_1RA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_1LE0RD_1RC0RD_1LA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3542_09 : ~halts (TM_from_str "1RB0RE_0LC0RF_0LE0RD_1LC---_1RA0LG_0RC0LB_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_0RE0LD_1RC---_1LA0RG_0LC0RB_1RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_10 : ~halts (TM_from_str "1RB0RE_0LC1LA_0LE1LD_1LC0LG_1RA0RF_1LB0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RA_0RE1RD_1RC0RG_1LA0LF_1RB0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_11 : ~halts (TM_from_str "1RB0RE_0LC1LC_0LD1LC_0RE0LF_1LF1RF_1RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_0RD1RC_0LE0RF_1RF1LF_1LA1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3542_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA0RG_0LE1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1LC_1LA0RB_0LA0LG_0RE1LC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_13 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1RA_1LB1LD_---1RF_1RG1RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1LA_1RB1RD_---1LF_1LG1LF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3542_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RF_1LA1RA_1LG1LB_0RD---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD1LF_1RA1LA_1RG1RB_0LD---_1LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_15 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LC0LD_1LE0LF_1RA1LE_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RC0RD_1RE0RF_1LA1RE_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_16 : ~halts (TM_from_str "1RB0RE_0RC1LF_1RD0RG_1LE0LD_1RA0LD_1RB0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1LD0LG_1RE0RD_1LA0RD_1LB0RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_17 : ~halts (TM_from_str "1RB0RE_0RC1LG_1RD0RG_1LE0LD_1RA1RF_---1LD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1LD0LG_1RE0RD_1LA1LF_---1RD_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_18 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LE0LD_0LB1LD_0RF0LC_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RE0RD_0RB1RD_0LF0RC_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_19 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA0LD_0RB1LG_0RC1LF_0LG---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA0RD_0LB1RG_0LC1RF_0RG---_0RB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3542_20 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LE0RB_1RA1RF_1LD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RC_1RE0LB_1LA1LF_1RD0LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_21 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1RB1LF_1LF0LC_0RE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1LB1RF_1RF0RC_0LE0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_22 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RB0RD_1RA0LE_1LF1LG_1LA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LB0LD_1LA0RE_1RF1RG_1RA1RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_23 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD1LD_1RA0LF_0LG1RF_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD1RD_1LA0RF_0RG1LF_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3542_24 : ~halts (TM_from_str "1RB0RE_1LC0RE_---0LD_1LE0LF_1RA0LB_1LD1LG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_---0RD_1RE0RF_1LA0RB_1RD1RG_1RF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
