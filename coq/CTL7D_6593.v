(* CTL7D_6593.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6593) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_00 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1RC_1LE0RF_0LF0RF_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1LC_1RE0LF_0RF0LF_0LA1RG_0RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_01 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LE0RD_1LB0RC_1RF0LG_---0RC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_1RE0LD_1RB0LC_1LF0RG_---0LC_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RE_1RC1RG_0LA1LF_0LE1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LE_1LC1LG_0RA1RF_0RE1LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD1RG_1LA1LG_0LC1RF_0RE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD1LG_1RA1RG_0RC1LF_0LE0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_04 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1RG_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_05 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD0RE_1LE0LA_0RA---_1LG1LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD0LE_1RE0RA_0LA---_1RG1RF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LE1RD_0RG0RB_1LF0LC_0RA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1RE1LD_0LG0LB_1RF0RC_0LA1RB_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6593_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RB_1LA1LE_1LG0RF_0RB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LB_1RA1RE_1RG0LF_0LB0RD_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6593_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RA_1RE0LA_1LF0RG_1LD1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LA_1LE0RA_1RF0LG_1RD1RA_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1LE1RF_0LA---_0LG0RD_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LA_1RE1LF_0RA---_0RG0LD_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6593_10 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LD0LD_1LE1LD_1RF1RC_1LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_1RD0RD_1RE1RD_1LF1LC_1RG1LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6593_11 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LF0RD_1LA0RC_---0LC_1RD0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1RF0LD_1RA0LC_---0RC_1LD0RF_1LA1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6593_12 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LF0RD_1LA0RC_---0LC_1RD0LF_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1RF0LD_1RA0LC_---0RC_1LD0RF_1LB1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6593_13 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD1LB_1LA0RE_1RA0RF_1RB1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1LD1RB_1RA0LE_1LA0LF_1LB1RC_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6593_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LE1RF_0RF1LB_0RF0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1RE1LF_0LF1RB_0LF0LA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_15 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LB_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB_0LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6593_16 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LD---_1LF1RE_1RA0RD_1LA1LE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RD---_1RF1LE_1LA0LD_1RA1RE_0LD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_17 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0LC_0RE0LC_1RF1RD_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD0RC_0LE0RC_1LF1LD_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_18 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RE_1LA0LD_1RF---_1RB1RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LE_1RA0RD_1LF---_1LB1LG_0LC1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_19 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0RC_0LE1LD_1RA1LF_1RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0LC_0RE1RD_1LA1RF_1LD0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_20 : ~halts (TM_from_str "1RB0RC_0RC0LA_1LD1RF_1LE---_0RB0LB_1RG0RB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1RD1LF_1RE---_0LB0RB_1LG0LB_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_21 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LA_1LC0LF_1RG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RA_1RC0RF_1LG0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_22 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LA_1LC1LF_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RA_1RC1RF_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_23 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6593_24 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RE_0LE0LC_0RB0LG_1LG---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LE_0RE0RC_0LB0RG_1RG---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
