(* CTL7D_060.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 60) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_00 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LC0LD_1RD0RE_1LF---_1LA0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RC0RD_1LD0LE_1RF---_1RA0LG_0LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_060_01 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RC0LD_1LE1RD_0LF0RF_0LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1LC0RD_1RE1LD_0RF0LF_0RG1RA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RG_1RE0LF_1LE1LB_1LA0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LG_1LE0RF_1RE1RB_1RA0RA_---1LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_060_03 : ~halts (TM_from_str "1RB0LB_1LC0RA_---0LD_0LE1LC_0LF0LE_0RG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_---0RD_0RE1RC_0RF0RE_0LG0LA_1LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_1RB1RE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_1LB1LE_0LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_05 : ~halts (TM_from_str "1RB0LB_1LC1LA_0LA0LD_1RE1LD_0RC1RF_---0RG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0RA0RD_1LE1RD_0LC1LF_---0LG_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_060_06 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_1RE0LA_1RA1RF_1LE0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_1LE0RA_1LA1LF_1RE0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_060_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_0LE0LF_1RD1RE_1LA1RF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_0RE0RF_1LD1LE_1RA1LF_0LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_08 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RA_1LA1RE_1RF0LF_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LA_1RA1LE_1LF0RF_0LA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_1LA0LD_1LG1LB_1RB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LF_1RA0RD_1RG1RB_1LB1LA_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_10 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_0LB1RF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_0RB1LF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_060_11 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD0RD_1LE0RA_---0LF_1RA1LF_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD0LD_1RE0LA_---0RF_1LA1RF_1LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_12 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1RD_1LA0RE_1LD0RF_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD1LD_1RA0LE_1RD0LF_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_13 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LB1RG_1LE0LD_0RC0LF_0LD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RB1LG_1RE0RD_0LC0RF_0RD0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_14 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LA0LE_0LE1LF_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RA0RE_0RE1RF_0RA0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_15 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0LE_1RG0LA_0LE0RF_1RD---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0RE_1LG0RA_0RE0LF_1LD---_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_16 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RE_0LE1RG_0RF0LA_1LD---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0LE_0RE1LG_0LF0RA_1RD---_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_17 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0RF_1LB0LG_1RF0LD_1RC---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RE_1LD0LF_1RB0RG_1LF0RD_1LC---_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_18 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LA_1RE0RG_0RF0RE_1RB1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0RA_1LE0LG_0LF0LE_1LB1RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_19 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LA_1RE1RG_0RF0RE_1RB1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0RA_1LE1LG_0LF0LE_1LB1RC_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_20 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LE_1LE1RG_1LF0RC_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_0LD0RE_1RE1LG_1RF0LC_1RA1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_21 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LG0RD_1LE1RF_1LA---_1RB0RC_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_0RG0LD_1RE1LF_1RA---_1LB0LC_0LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_060_22 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LA1RD_0RG1RE_1LF1RC_---0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RC_1RA1LD_0LG1LE_1RF1LC_---0RB_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_23 : ~halts (TM_from_str "1RB0LC_0RC1RA_0RD0RF_0RE1RD_0LF1LA_1LG---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0LD0LF_0LE1LD_0RF1RA_1RG---_0RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_060_24 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_0LE1LC_0RA0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LA_0RE1RC_0LA0RF_1RG---_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
