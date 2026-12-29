(* CTL7D_6823.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6823) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_00 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD---_1LE0LB_1RA0LD_1RG0LE_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_0RD---_1RE0RB_1LA0RD_1LG0RE_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_01 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD0LD_0LA0RA_1LF0RG_0LB1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1LD0RD_0RA0LA_1RF0LG_0RB1RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_02 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LC1LD_1RA0LF_0RE0RB_1LG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0RC1RD_1LA0RF_0LE0LB_1RG0RF_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_03 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA1LD_0LB0RB_1RF0LD_0RD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA1RD_0RB0LB_1LF0RD_0LD0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD1LB_1RA0LF_0RG1RC_1LA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD1RB_1LA0RF_0LG1LC_1RA1RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1LA0RE_1RF1RA_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1RA0LE_1LF1LA_0LA0LG_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RE---_0RA1RF_0RB1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LE---_0LA1LF_0LB1LG_0RG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0LA1RE_0RA1RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0RA1LE_0LA1LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_08 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0RB1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0LB1LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_09 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0RA1RF_1LC1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0LA1LF_1RC1LD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RF0LD_1RA0LA_0RB1RG_0LA0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LF0RD_1LA0RA_0LB1LG_0RA0LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0LD_1LC1LD_0RA1RB_0RG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE0RD_1RC1RD_0LA1LB_0LG1LE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_12 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0LF_0RE0LA_1LF1RA_1RF0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0LD0RF_0LE0RA_1RF1LA_1LF0RG_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_13 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1LF_1RG1LB_1LF1RD_0RD1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1RF_1LG1RB_1RF1LD_0LD1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_14 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0RF_0LE---_1LE0LA_1LA0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD0LF_0RE---_1RE0RA_1RA0RG_1RF1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_15 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LD0RA_0LF1RE_1LF---_1RG0LC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_0RD0LA_0RF1LE_1RF---_1LG0RC_1LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_16 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RB_---1LA_0RF0LF_1LG0LE_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0LB_---1RA_0LF0RF_1RG0RE_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_17 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RD_0RG0LA_1LF---_1RA0LF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LD_0LG0RA_1RF---_1LA0RF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_18 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_1LC0RA_1RA1LF_0RG0RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_1RC0LA_1LA1RF_0LG0LA_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_19 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LF1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RF1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6823_20 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RB0LC_1RF1RE_0RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1RD1RC_0LB0RC_1LF1LE_0LG0LA_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_21 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1LG_1LE1LC_1RA1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1RG_1RE1RC_1LA1RF_0RB0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6823_22 : ~halts (TM_from_str "1RB1RF_0RC0LE_0LD0RG_1LD1LA_---1RA_0RA0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0RD0LG_1RD1RA_---1LA_0LA0RF_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6823_23 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0RD_1LD0LE_1LF1RD_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD0LD_1RD0RE_1RF1LD_1LG1RC_---1LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6823_24 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RB_0LE0RD_1RA1LF_1RA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LB_0RE0LD_1LA1RF_1LA0RF_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
