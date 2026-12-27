(* CTL7D_3390.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3390) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LG1RD_0RB1LA_1LF0LD_1LD1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RG1LD_0LB1RA_1RF0RD_1RD1RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3390_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1RC_0LC0LF_0LG---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1LC_0RC0RF_0RG---_0RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RB1LD_1RG1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LB1RD_1LG1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE0RD_1LA0LB_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA1RD_1RE0LD_1RA0RB_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE0LG_1RF0RE_0RA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE0RG_1LF0LE_0LA0RB_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RG_1LA0LA_1LF1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LG_1RA0RA_1RF1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_07 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE1LD_0LB1LA_---1RF_0RG1RF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1LE1RD_0RB1RA_---1LF_0LG1LF_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_08 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LG1RD_0RB1LA_1RF0LD_0RC---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RG1LD_0LB1RA_1LF0RD_0LC---_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_09 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0LD_0LE0LB_1RF0LC_1RG---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0RD_0RE0RB_1LF0RC_1LG---_0LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_0RE1RD_1RF0LG_0RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_0LE1LD_1LF0RG_0LA---_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_0LE1LD_1RC1LE_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_0RE1RD_1LC1RE_1LG1LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA1LG_1LA0LE_0RA1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA1RG_1RA0RE_0LA1RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_13 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RE_1LG0LC_1RF0LF_1RD1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LE_1RG0RC_1LF0RF_1LD1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3390_14 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD1LF_1RE---_1LF0LC_1LB0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD1RF_1LE---_1RF0RC_1RB0LG_1LA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_15 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RF_1LA0LA_0RD0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LF_1RA0RA_0LD0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD---_1RE0LF_1LA0LF_0LG1LG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD---_1LE0RF_1RA0RF_0RG1RG_0LA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1LG_1LE1RA_1LA1LF_0LC---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1RG_1RE1LA_1RA1RF_0RC---_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1LD0LA_1LA0LA_---0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1RD0RA_1RA0RA_---0LG_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD---_1LE1RD_1LA1LF_1LG1RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD---_1RE1LD_1RA1RF_1RG1LA_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LE_0LE0RF_1RB1LF_1RG1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RE_0RE0LF_1LB1RF_1LG1RE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RF_1LA1RB_1LA0LA_1RG---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LF_1RA1LB_1RA0RA_1LG---_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_22 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_23 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RF_1RE0RA_1LA0LE_0RB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LF_1LE0LA_1RA0RE_0LB0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3390_24 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_1RB1LA_0RF0LC_0LB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LG_1LB1RA_0LF0RC_0RB---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
