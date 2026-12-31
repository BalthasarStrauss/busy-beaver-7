(* CTL7D_6961.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6961) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_00 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LE1RD_0RD0RB_1LA1RD_0LA---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_0RE1LD_0LD0LB_1RA1LD_0RA---_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1LA_0RD1RE_0RB---_0LA1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LC1RA_0LD1LE_0LB---_0RA1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_1RB---_1LE0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA1RD_1LB---_1RE0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_03 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD---_1RE0LE_1LA1RC_0LA1LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD---_1LE0RE_1RA1LC_0RA1RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_04 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0LF_1RE0LE_1LA1RG_0LA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0RF_1LE0RE_1RA1LG_0RA1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_05 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LF_1LE1LD_0RA0LC_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RF_1RE1RD_0LA0RC_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_06 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1LD_0RD1RF_0RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1RD_0LD1LF_0LG---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_07 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1LE_0LE1LD_1RF---_0RA0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1RE_0RE1RD_1LF---_0LA0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_08 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1LE_0LE1LD_1RF---_0RA0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD1RE_0RE1RD_1LF---_0LA0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_0LC0LG_1RF0RF_0RA---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_0RC0RG_1LF0LF_0LA---_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6961_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LG0LD_0LE---_1LF1LA_1LB0LB_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_0RG0RD_0RE---_1RF1RA_1RB0RB_1LF0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6961_11 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RF_0LE---_1RF0LG_1RG0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD0LF_0RE---_1LF0RG_1LG0LA_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6961_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1LG1LC_0RG1RF_---1LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0LE_1RG1RC_0LG1LF_---1RG_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_13 : ~halts (TM_from_str "1RB0RB_0LC1LC_1RD1RC_1LE0RF_1LD1LA_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RC_1LD1LC_1RE0LF_1RD1RA_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_14 : ~halts (TM_from_str "1RB0RB_0RC0RB_1RD0LG_0LE1RA_0LA1LF_1LE---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_1LD0RG_0RE1LA_0RA1RF_1RE---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6961_15 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RE0LD_1RA0LF_1RD1RA_0LA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0LE0RD_1LA0RF_1LD1LA_0RA0RG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_16 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD0LF_0RE---_0RF0RB_1LF0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_1LD0RF_0LE---_0LF0LB_1RF0RG_0RC1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_17 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD0LD_1LA0RC_0RF0RG_1RA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD0RD_1RA0LC_0LF0LG_1LA1RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_18 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD1RG_0RE0LE_1LE1LA_1RB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD1LG_0LE0RE_1RE1RA_1LB1LF_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_19 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RG_1LG0LE_1RG0RF_1LC1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LG_1RG0RE_1LG0LF_1RC1LE_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_20 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD1LF_0LE0RE_1LA0LF_1LD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD1RF_0RE0LE_1RA0RF_1RD0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_21 : ~halts (TM_from_str "1RB0RD_1LB1RC_0LD1RC_0LE1LD_1RF0LE_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1LC_0RD1LC_0RE1RD_1LF0RE_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_22 : ~halts (TM_from_str "1RB0RD_1LC1LC_0LD1RC_0LE1LD_1RF0LE_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_0RD1LC_0RE1RD_1LF0RE_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6961_23 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD1RF_1RA0LE_1LF1RE_0RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD1LF_1LA0RE_1RF1LE_0LG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6961_24 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB1RB_1RF1RG_1LB1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB1LB_1LF1LG_1RB1LC_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
