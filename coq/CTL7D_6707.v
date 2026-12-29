(* CTL7D_6707.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6707) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_0RB0LE_0LF1LD_1RC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LF_0LB0RE_0RF1RD_1LC0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_01 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_0RG0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_0LG0LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_0RG0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_0LG0LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6707_03 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6707_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RD_1RA---_0RD1LF_0LG0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LD_1LA---_0LD1RF_0RG0RF_1RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_05 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RE1RF_1LA1LE_1RG0RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_---1RD_0LE1LF_1RA1RE_1LG0LD_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_0LF0LA_0RF0RG_1RA---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_0RF0RA_0LF0LG_1LA---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC0LE_1LF1LG_---0LB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD0LB_1RC0RE_1RF1RG_---0RB_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LC_---1LA_1LA1RC_1RG0RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0RC_---1RA_1RA1LC_1LG0LB_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6707_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LD_1RF1LA_0LC1LE_---0RB_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0RD_1LF1RA_0RC1RE_---0LB_0LB1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_10 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LF_0RE0RA_1LF1RF_0LA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RF_0LE0LA_1RF1LF_0RA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_11 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB0RE_---0LF_1RB1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB0LE_---0RF_1LB1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1LE1LF_1LB1LD_1LG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1RE1RF_1RB1RD_1RG---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6707_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD0RB_1RE1RE_1LA1RB_1LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD0LB_1LE1LE_1RA1LB_1RA0RG_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0RF_---0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0LF_---0RG_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0RF_---0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0LF_---0RG_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6707_16 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD0RA_1RE1RG_1LF1LE_0RB0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD0LA_1LE1LG_1RF1RE_0LB0RE_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_17 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0RD_1LB0RC_1RD0LE_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RE0LD_1RB0LC_1LD0RE_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_18 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LE0RD_1LB0RC_1RD0LF_1LA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1RE0LD_1RB0LC_1LD0RF_1RA0RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LA0LD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_20 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD1LC_1LE0RF_1RF0LE_1LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_0RD1RC_1RE0LF_1LF0RE_1RB0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA0LD_0LC0RB_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA0RD_0RC0LB_1RG0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6707_22 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD0RD_0RE1RC_1RF1LG_1LE---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LD0LD_0LE1LC_1LF1RG_1RE---_1RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6707_23 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD1LC_1RE0LE_1LA0RF_0RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LD1RC_1LE0RE_1RA0LF_0LB1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6707_24 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1LG_0LE1LC_1LF1LD_1RA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1RG_0RE1RC_1RF1RD_1LA0RE_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
