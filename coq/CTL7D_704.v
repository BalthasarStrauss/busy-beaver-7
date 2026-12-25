(* CTL7D_704.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 704) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG1LD_1LE0RB_1RB0LD_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG1RD_1RE0LB_1LB0RD_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_704_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG1LD_1LE1LG_0RF1LC_1LG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG1RD_1RE1RG_0LF1RC_1RG1LB_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RC0LD_1LE1LC_1RA0RD_0LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LC0RD_1RE1RC_1LA0LD_0RE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG1LD_1LE0LD_1LA---_1LB0RC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG1RD_1RE0RD_1RA---_1RB0LC_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0RF_1RA0LF_1RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RB_0RE0LF_1LA0RF_1LE1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_1LE1LC_1RC1RD_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RB_1RE1RC_1LC1LD_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1RC_1RB0LD_0RD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1LC_1LB0RD_0LD0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1RC_1RB0LD_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1LC_1LB0RD_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1RC_1RB0LD_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1LC_1LB0RD_0LD1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0RE0LG_1LB0RF_0RA1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RD_0LE0RG_1RB0LF_0LA1LA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0RE0LG_1LB1LF_0RA1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RD_0LE0RG_1RB1RF_0LA1LA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LC_1LA1RB_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RC_1RA1LB_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_0RA1LB_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_0LA1RB_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LC_1RE0LB_1RC1LA_1LG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RC_1LE0RB_1LC1RA_1RG1LF_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0RD_1LF1LB_1RB0LC_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0LD_1RF1RB_1LB0RC_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_0LE---_0RB1LG_1LG1RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_0RE---_0LB1RG_1RG1LA_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC0LC_1RB1RC_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC0RC_1LB1LC_1LG0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC1RG_1RB0LC_---1RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC1LG_1LB0RC_---1LD_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LE1LB_1RB0LC_0RG0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RE1RB_1LB0RC_0LG0RD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF0LD_1LE1LG_1LB0LC_1RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF0RD_1RE1RG_1RB0RC_1LA0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LC1RE_0RF0RG_1LD0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_0RC1LE_0LF0LG_1RD0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_21 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LC1RE_0RF0RG_1LD0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_0RC1LE_0LF0LG_1RD0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_704_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA1LD_0LE1LG_0LB1LD_0RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA1RD_0RE1RG_0RB1RD_0LA0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_704_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA1LD_1LE1LD_1LF0LG_0LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA1RD_1RE1RD_1RF0RG_0RC1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_704_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB1LD_1LE0RG_0LB0RD_0RC1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB1RD_1RE0LG_0RB0LD_0LC1LF_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
