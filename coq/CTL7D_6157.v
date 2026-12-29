(* CTL7D_6157.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6157) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_00 : ~halts (TM_from_str "1RB1LB_1LC---_1LE0RD_1LF1RC_1RC0LF_0LG0RA_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1RE0LD_1RF1LC_1LC0RF_0RG0LA_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_01 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RA0LD_1LE1LG_1RF1LB_1RB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LA0RD_1RE1RG_1LF1RB_1LB0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_02 : ~halts (TM_from_str "1RB1LB_1RC1RG_1RD1RB_1LD0RE_0RD0LF_1LF0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1LD1LB_1RD0LE_0LD0RF_1RF0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6157_03 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LD0RB_0LE0LD_1RA1LF_---1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RD0LB_0RE0RD_1LA1RF_---1RG_0RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6157_04 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RF_0LA1LE_1RF1RC_1LG0RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LF_0RA1RE_1LF1LC_1RG0LC_1RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_05 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA---_1RE1RD_1LF0LG_0RB0RF_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA---_1LE1LD_1RF0RG_0LB0LF_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_06 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LG0LD_0RE---_1RF1LB_1LA1RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0RG0RD_0LE---_1LF1RB_1RA1LE_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RB_1LE1RC_0RD0LF_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LB_1RE1LC_0LD0RF_0RA0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_08 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1RA0RF_1LF0LA_0RG1LB_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1LA0LF_1RF0RA_0LG1RB_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6157_09 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LA0LD_1LD1RE_1RA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LG_1RA0RD_1RD1LE_1LA0LB_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_10 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0LA_1LG1LA_1LF0LC_1RF0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0RA_1RG1RA_1RF0RC_1LF0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LF_---1LE_0LF1LA_0LG1RB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0RF_---1RE_0RF1RA_0RG1LB_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RE_1LC0LG_1LF1RC_1LB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LE_1RC0RG_1RF1LC_1RB0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1LF_0LD1RA_0RB1RF_0LA---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1RF_0RD1LA_0LB1LF_0RA---_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_14 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD0LA_1LE1RD_0LF1LC_1LC---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD0RA_1RE1LD_0RF1RC_1RC---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_15 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_16 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LB0LD_1LA1RF_1LC0RE_0RG---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RB0RD_1RA1LF_1RC0LE_0LG---_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6157_17 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0RA_0LE1LG_1RE1LF_0LD0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD0LA_0RE1RG_1LE1RF_0RD0RB_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_18 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_0RD0LA_1LB0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0LE1RF_0LD0RA_1RB0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_19 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_1LB0LA_1LE0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0LE1RF_1RB0RA_1RE0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_20 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_1LG0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LA0RD_0LD1RE_1RB0RC_1RG0LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_21 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RA0LD_0RE1LG_1RF0LC_1LA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0LA0RD_0LE1RG_1LF0RC_1RA0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_22 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE---_1LF0LA_1LG1LE_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE---_1RF0RA_1RG1RE_1LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0LD1RE_1RF---_1LG0LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0RD1LE_1LF---_1RG0RA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6157_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0RG_0LE---_1LE1LF_1LE0LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0LG_0RE---_1RE1RF_1RE0RA_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
