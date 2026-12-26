(* CTL7D_1895.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1895) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_00 : ~halts (TM_from_str "1RB1RC_1LA---_1LF1LD_1LG0RE_1RA0RF_1RD0LF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RF1RD_1RG0LE_1LA0LF_1LD0RF_1RC0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_01 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LE_1LF0RG_0LA0LD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RE_1RF0LG_0RA0RD_0RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_02 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA1LD_0LE0RF_1RC1LD_1RG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LA1RD_0RE0LF_1LC1RD_1LG0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD1RA_1RE1LE_0LF0LD_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD1LA_1LE1RE_0RF0RD_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_04 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1RG_1LE0LF_1RA0LA_1LD1LF_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD1LG_1RE0RF_1LA0RA_1RD1RF_0RG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1895_05 : ~halts (TM_from_str "1RB1RC_1RC0LA_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RA_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_06 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_0RC0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_0LC0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_07 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_1RB0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_1LB0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1895_08 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RE_0LA1LD_0RF1RG_---1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LE_0RA1RD_0LF1LG_---1LG_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_09 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_1LB1LD_0LE1RF_0RG1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_1RB1RD_0RE1LF_0LG1RG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_10 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LD1RF_1LE1LB_0LA1LC_0RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_0RD1LF_1RE1RB_0RA1RC_0LA0LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_11 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD1RA_1LE0LD_0LF0RG_1LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD1LA_1RE0RD_0RF0LG_1RB1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_12 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RG_0RF0LE_1LB0LD_1LA---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LG_0LF0RE_1RB0RD_1RA---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1895_13 : ~halts (TM_from_str "1RB1RD_0RC---_1LC0RA_1LG0LE_0LF1RF_1LD0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RC0LA_1RG0RE_0RF1LF_1RD0LG_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_14 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1LB0LA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1RB0RA_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_15 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LC_1LE0RG_1RF0LD_1LG1LF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0RC_1RE0LG_1LF0RD_1RG1RF_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_16 : ~halts (TM_from_str "1RB1RD_0RC1LF_1RD0RC_1RE0LD_0LF1RA_---1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1LD0LC_1LE0RD_0RF1LA_---1RG_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_17 : ~halts (TM_from_str "1RB1RD_1LC0LE_---1RA_1LB1RF_0LA1LE_0LF1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---1LA_1RB1LF_0RA1RE_0RF1LG_0LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_18 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD1LB_0RE0RA_0LE1RA_1LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD1RB_0LE0LA_0RE1LA_1RC1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_19 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LC_0RE0LF_1LA1RG_1LE1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0RC_0LE0RF_1RA1LG_1RE1RB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1895_20 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LC0LD_1RE0LF_1RA1RD_0LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RC0RD_1LE0RF_1LA1LD_0RD1RD_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_21 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE1LD_1RA0LC_0LF---_1LA1LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE1RD_1LA0RC_0RF---_1RA1RF_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_22 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RF0LF_1RB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LF0RF_1LB0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_23 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_0RF1LF_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_0LF1RF_0LG1RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1895_24 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD1LC_0RG1LE_1RF0LE_0RA---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD1RC_0LG1RE_1LF0RE_0LA---_1LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
