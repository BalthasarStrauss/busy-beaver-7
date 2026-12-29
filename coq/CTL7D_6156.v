(* CTL7D_6156.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6156) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6156_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RD_0LD1RE_1RF---_0RB0RF_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LD_0RD1LE_1LF---_0LB0LF_1LB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LF0RD_---0RE_1LB1RA_0LG0LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RF0LD_---0LE_1RB1LA_0RG0RC_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1LE1RC_0LF0RG_0RF1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0LD_1RE1LC_0RF0LG_0LF1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_03 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RB_0LD1LA_1LF0RB_1RA0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LB_0RD1RA_1RF0LB_1LA0RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD0RA_1LB---_1LF1RE_0LG1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1RD0LA_1RB---_1RF1LE_0RG1RC_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_05 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1RC_1LE1LF_1RD0RB_1LA0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1LC_1RE1RF_1LD0LB_1RA0RA_---0RE") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1LB_0RF1RE_1RD0LB_1LG---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1RB_0LF1LE_1LD0RB_1RG---_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_07 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RF_1RE0RF_1LA0RD_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LF_1LE0LF_1RA0LD_1RB1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LD1LE_1RC1LA_0RB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1LG_1RD1RE_1LC1RA_0LB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_09 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RC_1LF1LG_1RE0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LC_1RF1RG_1LE0RE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0RE0LD_0LB0RB_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_0LE0RD_0RB0LB_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_11 : ~halts (TM_from_str "1RB0RB_0LC1RA_1RE1LD_0RA0LE_1RF0LE_1LC1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1LE1RD_0LA0RE_1LF0RE_1RC1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_12 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LC0RB_0RE0RA_0RF0LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RC0LB_0LE0LA_0LF0RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_13 : ~halts (TM_from_str "1RB0RD_0LC---_0LB1RD_1RE0LG_1LF0RE_0RA0LC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RB1LD_1LE0RG_1RF0LE_0LA0RC_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_14 : ~halts (TM_from_str "1RB0RD_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG0RD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_15 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1RD_0LE1RD_0LC1RF_0RB---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RG1LD_0RE1LD_0RC1LF_0LB---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_16 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RB0RD_1LF1LG_1LA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LB0LD_1RF1RG_1RA---_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6156_17 : ~halts (TM_from_str "1RB0RD_1RC0RF_0LA---_0RE0LG_1RF1RE_1LD0RB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_0RA---_0LE0RG_1LF1LE_1RD0LB_1RA0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_18 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA1LD_1LB0RF_1RF1RA_1LG1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LA1RD_1RB0LF_1LF1LA_1RG1LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6156_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RE1LF_0LC0RB_1LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LE1RF_0RC0LB_1RG1RC_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_20 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RB_---1LA_0LD0LF_1RB1LG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LB_---1RA_0RD0RF_1LB1RG_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_21 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LD_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_1LE0RA_0LF0RB_0LD0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LB_1RC1RD_1RE0LA_0RF0LB_0RD0RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_23 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0RG_1LD0LE_1RA1RE_1LF0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD0LG_1RD0RE_1LA1LE_1RF0RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6156_24 : ~halts (TM_from_str "1RB1LB_0RC0RG_0RD1LF_1LE---_0LE1RA_1LB---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_0LD1RF_1RE---_0RE1LA_1RB---_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
