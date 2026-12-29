(* CTL7D_6672.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6672) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6672_00 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_1RG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_1LG1RF_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD1RG_0LE0RG_1LA1RC_1LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD1LG_0RE0LG_1RA1LC_1RB0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1RF_0LA0RE_1RF1LC_0RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD1LF_0RA0LE_1LF1RC_0LA1RG_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LG0LD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_04 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RD_0RE1LD_1RF0LF_1LE1LG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LD_0LE1RD_1LF0RF_1RE1RG_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_0LE0RA_1RC0RF_0LA---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0LE_0RE0LA_1LC0LF_0RA---_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF1RD_0LB1LE_1LA0LE_1LD0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF1LD_0RB1RE_1RA0RE_1RD0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_07 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RE_0RB1LE_1LD0LF_0RD1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LE_0LB1RE_1RD0RF_0LD1RA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6672_08 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RD0LB_0LA1RE_0RF---_1RG0RF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0LD0RB_0RA1LE_0LF---_1LG0LF_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6672_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1RA_1LG0RE_0RF---_1RD1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1LA_1RG0LE_0LF---_1LD1LG_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6672_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LE1LD_0LB0RF_1RA0LC_---1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RE1RD_0RB0LF_1LA0RC_---1LG_0LD1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_11 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LD1LC_0RA1LG_0LF1LF_1RA1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_0RD1RC_0LA1RG_0RF1RF_1LA1RB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_12 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD1RB_1LE0RG_1LB0LE_0RD0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_0RD1LB_1RE0LG_1RB0RE_0LD0RA_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_13 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD1RB_1LE0RG_1LB0LE_0RD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_0RD1LB_1RE0LG_1RB0RE_0LD0RA_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_14 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_15 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA1LD_1LE1LF_0LC0LG_1RG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA1RD_1RE1RF_0RC0RG_1LG---_0RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_16 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD0LB_1RG1RE_1RF0LA_---1RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD0RB_1LG1LE_1LF0RA_---1LC_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_17 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RD1RA_1RE0LF_0RB---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LD1LA_1LE0RF_0LB---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6672_18 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RD1LB_1RE1RA_---0RF_0LA1RG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LD1RB_1LE1LA_---0LF_0RA1LG_0RG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_19 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC0LC_0RF0LG_0LA---_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_0LC0RC_0LF0RG_0RA---_1RF0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6672_20 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LE1LD_1RB0LG_1LF1RF_0RA1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RE1RD_1LB0RG_1RF1LF_0LA1RB_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_21 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0LC_0LB1LF_1LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LC0RC_0RB1RF_1RG0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_22 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RE1LD_1LC0LG_1RF0RF_1LB1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_1LE1RD_1RC0RG_1LF0LF_1RB1LE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6672_23 : ~halts (TM_from_str "1RB0RE_0RC---_0LD1RG_1LE0LE_0RC1RF_1LF1LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0RD1LG_1RE0RE_0LC1LF_1RF1RD_1LA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6672_24 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD0LG_1LA1RC_---1RF_1LC1RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LC_1LD0RG_1RA1LC_---1LF_1RC1LA_0RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
