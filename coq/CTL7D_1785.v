(* CTL7D_1785.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1785) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_00 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RB1LD_1LC0LC_0RG1LA_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1LB1RD_1RC0RC_0LG1RA_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RB1LD_1LE0LC_1LF0RA_1RG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1LB1RD_1RE0RC_1RF0LA_1LG1LC_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_02 : ~halts (TM_from_str "1RB1RF_0LC1RF_0LD1LC_0RE0LE_1RA0LE_1RG0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LF_0RD1RC_0LE0RE_1LA0RE_1LG0LE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_03 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LE1LD_0LE---_0RA0LG_0RA0LB_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LF_1RE1RD_0RE---_0LA0RG_0LA0RB_0RF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_04 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LD0LB_1LE0LC_1RA0LD_0RE0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1RD0RB_1RE0RC_1LA0RD_0LE0LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1785_05 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LD1LB_1LE1LF_1RA1RF_1LG0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1RD1RB_1RE1RF_1LA1LF_1RG0LE_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1785_06 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RE1RD_0RB0LD_1LF0RC_0LF1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1LE1LD_0LB0RD_1RF0LC_0RF1RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_07 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1LC_1RE1LD_0RF0LC_1RG0LD_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0RD1RC_1LE1RD_0LF0RC_1LG0RD_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_08 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1RC_1LE0RG_1LF1LE_0RC0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0RD1LC_1RE0LG_1RF1RE_0LC0RF_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_09 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LG_1RE0LG_1RF0RF_0LC0RA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RG_1LE0RG_1LF0LF_0RC0LA_1RF1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_10 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0RC_1RE0LE_1LE0LF_1RG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0LD0LC_1LE0RE_1RE0RF_1LG1RF_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_11 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0RG_1LE1LF_1LC1LG_0RA1RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0LD0LG_1RE1RF_1RC1RG_0LA1LC_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_12 : ~halts (TM_from_str "1RB1RF_0RC---_1LC1LD_1LE---_0RA1LG_0RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RC1RD_1RE---_0LA1RG_0LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_13 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LA_1RE0LG_1RA0RF_0LG0RD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RA_1LE0RG_1LA0LF_0RG0LD_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_14 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LC_0LE0LC_0RF0RC_1LG1RE_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RC_0RE0RC_0LF0LC_1RG1LE_1LG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_15 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LC_1LE0LF_1RA1LC_0RD0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RC_1RE0RF_1LA1RC_0LD0LG_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_16 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LE_1LE1LG_1RF1LD_0RG0RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RE_1RE1RG_1LF1RD_0LG0LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_17 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RE_1RE0LG_1RA1LE_0LC0LD_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LE_1LE0RG_1LA1RE_0RC0RD_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_18 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE0LA_1RC0LE_1LG1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE0RA_1LC0RE_1RG1RF_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_19 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RG_1LE0LC_1RA1LD_1LC0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LG_1RE0RC_1LA1RD_1RC0LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_20 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LE_1LE0LA_0RA0LD_1RG0RD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1RE_1RE0RA_0LA0RD_1LG0LD_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_21 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LF_1LE1LG_1RF1LD_0RG0RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1RF_1RE1RG_1LF1RD_0LG0LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_22 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LG_1RE0RG_1LC0RF_1LE1RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1RG_1LE0LG_1RC0LF_1RE1LD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_23 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RA_1LE0LG_0LF1RE_0RB1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LA_1RE0RG_0RF1LE_0LB1LG_0RD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1785_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RC_0LE0LA_1LB0LE_1LF1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LC_0RE0RA_1RB0RE_1RF1RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
