(* CTL7D_3698.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3698) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE1RD_0RC1RG_1LA0LA_0LG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RE1LD_0LC1LG_1RA0RA_0RG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0RE0RB_1LF1LG_0LA0RG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0LE0LB_1RF1RG_0RA0LG_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_02 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1RF_1LD1LA_1RB1LE_---1RG_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_0LD1LF_1RD1RA_1LB1RE_---1LG_0LE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RF_1LE0RF_---1LF_0LG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LF_1RE0LF_---1RF_0RG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3698_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RC_0RE0RD_1LA1LF_0LG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LC_0LE0LD_1RA1RF_0RG---_1RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RD_1LA1RG_1LA0LA_1RB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LD_1RA1LG_1RA0RA_1LB0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA1LD_0RF0LF_0LD0LE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1RA1RD_0LF0RF_0RD0RE_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA0RE_1RF0LA_1LE---_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA0LE_1LF0RA_1RE---_0RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RA_0LE1RF_0LA1LA_1RG---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LA_0RE1LF_0RA1RA_1LG---_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_10 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1LF_0LA1LB_1RC0LF_0RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1RF_0RA1RB_1LC0RF_0LG0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RG_1LE0RF_1RB0LF_1RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LG_1RE0LF_1LB0RF_1LA0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0LA_1LE1RE_1LF0LB_1LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0RA_1RE1LE_1RF0RB_1RA1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD0RF_1LE0RF_---1LF_0LG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD0LF_1RE0LF_---1RF_0RG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3698_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD1RB_1LA1RF_1LA1LE_0RG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD1LB_1RA1LF_1RA1RE_0LG1LB_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_15 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RG_1LD0RA_1LF1RC_1LB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD1LG_1RD0LA_1RF1LC_1RB1RA_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_16 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0LA_1LE1RA_---0LF_1LG0RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0RA_1RE1LA_---0RF_1RG0LF_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_17 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA---_1LA0LA_1LF0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA---_1RA0RA_1RF0LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RF_1LE0LE_1RB0LD_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LF_1RE0RE_1LB0RD_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_19 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LC1RD_0RE1LE_1LF0LA_1RB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RC1LD_0LE1RE_1RF0RA_1LB0LE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1LA1RB_1LC0LF_1LA1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RA_1RA1LB_1RC0RF_1RA1RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_21 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RD_0LA0RA_1LF1LE_1LD0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LD_0RA0LA_1RF1RE_1RD0RC_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_22 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0LD_1RE0LC_1RF0RD_0LG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0RD_1LE0RC_1LF0LD_0RG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_23 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1RG1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1LG1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3698_24 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
