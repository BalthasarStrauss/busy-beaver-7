(* CTL7D_6684.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6684) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_00 : ~halts (TM_from_str "1RB0RC_0LC1RA_0LD1LC_0RA1LE_---0LF_0LG1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_0RD1RC_0LA1RE_---0RF_0RG1RG_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_01 : ~halts (TM_from_str "1RB0RC_0RC1RB_1RD1RA_1RE0LF_1LF---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1LD1LA_1LE0RF_1RF---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_02 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD1RB_1LE1RG_1LB0LE_0RD0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_0RD1LB_1RE1LG_1RB0RE_0LD0RA_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_03 : ~halts (TM_from_str "1RB0RC_1LA---_0LB1LD_0LE0LA_1LF0RG_1RG0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RB1RD_0RE0RA_1RF0LG_1LG0RF_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_04 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LD_1LC1LF_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RD_1RC1RF_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_05 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LE0LD_1RD1LB_1RF0RG_---1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1RE0RD_1LD1RB_1LF0LG_---1LG_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_06 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RF0RD_0RE0LD_0LF1RG_1LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LF0LD_0LE0RD_0RF1LG_1RD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_08 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1RF_0LB0LA_1LB1LE_1LE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1LD1LF_0RB0RA_1RB1RE_1RE1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_09 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0RA_0RE0LG_1RF0LC_0LG1RC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD0LA_0LE0RG_1LF0RC_0RG1LC_0RD1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_10 : ~halts (TM_from_str "1RB0RD_1LC0LA_1LD1LA_1RA0LE_0LF---_1LG0RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_1RD1RA_1LA0RE_0RF---_1RG0LD_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6684_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LD_0LE0RB_1LF---_1LC1RD_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RD_0RE0LB_1RF---_1RC1LD_0LF0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6684_12 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF0RG_1RD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF0LG_1LD0LA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_13 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LD1LE_0RF0LC_1LD0LB_---1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RD1RE_0LF0RC_1RD0RB_---1LG_1LA0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6684_14 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB1RD_1RF---_1LB1RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB1LD_1LF---_1RB1LG_0LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_15 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_0LB1RB_1RF0RB_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LE1RD_0RB1LB_1LF0LB_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_16 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_0RF1LA_1LC0LF_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1LD_0LF1RA_1RC0RF_1RB0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_17 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RG1LE_1RB0RF_---1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LG1RE_1LB0LF_---1LC_0LA1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_18 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RF0RB_1LE0LC_1RD0LD_0LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0LF0LB_1RE0RC_1LD0RD_0RA1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_19 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RA0RB_1LE0LD_1LF1RC_1LB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LA0LB_1RE0RD_1RF1LC_1RB0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6684_20 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_1RB1LB_1LF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_1LB1RB_1RF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_21 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0RG_1LE0LG_0RF1RB_0LC1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0LG_1RE0RG_0LF1LB_0RC1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_22 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_23 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD0RG_1LE0LF_1RF1RB_1LE0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD0LG_1RE0RF_1LF1LB_1RE0RC_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6684_24 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1LG1RE_1RA1LA_0LC0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LD1RC_1RG1LE_1LA1RA_0RC0LC_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
