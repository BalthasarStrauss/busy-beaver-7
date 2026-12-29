(* CTL7D_6605.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6605) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_00 : ~halts (TM_from_str "1RB1LB_1RC1LA_0LD0RG_1RB0LE_1LF1LE_1RG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_0RD0LG_1LB0RE_1RF1RE_1LG1RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_01 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LF0RE_1RC0RA_1RA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RF0LE_1LC0LA_1LA0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6605_02 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LD1LC_0LE0LA_1RA---_0RG1RA_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RD1RC_0RE0RA_1LA---_0LG1LA_0RB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_03 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LD_0RF1RB_1LF1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RD_0LF1LB_1RF1LE_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6605_04 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LA1RE_0LG0LA_1RF1RA_---0RD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RA1LE_0RG0RA_1LF1LA_---0LD_0LB0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6605_05 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_---1RE_1LB0LB_1RA0RG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LF_---1LE_1RB0RB_1LA0LG_1LE1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LB0LD_1LC0RF_1RB---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0RE_1RB0RD_1RC0LF_1LB---_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6605_07 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LD1LB_0RE1RF_1RF0RG_1RE1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_0RD1RB_0LE1LF_1LF0LG_1LE1LA_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_08 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LD1LB_0RE1RG_1RF0RA_---0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_0RD1RB_0LE1LG_1LF0LA_---0LG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_09 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RD_1LG0RE_0LA1RF_1RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LD_1RG0LE_0RA1LF_1LG0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6605_10 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD---_1LA1RF_1RD0LE_0RF0RG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_0LD---_1RA1LF_1LD0RE_0LF0LG_1LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RF0LA_1LB0LE_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LF0RA_1RB0RE_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_12 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RD_1RE0LA_1RA0LA_0LA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0LD_1LE0RA_1LA0RA_0RA1RA_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_13 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1RG_1LA1RD_0LD0RC_0LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1LG_1RA1LD_0RD0LC_0RA0RD_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_0RC0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_15 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0RC_1LD1RE_0RF1LF_---0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD0LC_1RD1LE_0LF1RF_---0RA_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_16 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0LB1LC_0RA0LG_1RA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0RB1RC_0LA0RG_1LA1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RG_1RD0LG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LG_1LD0RG_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_18 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LG1LD_0RA0RE_1LB0LF_0LE1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RG1RD_0LA0LE_1RB0RF_0RE1RE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_19 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_0RD1RE_0LG1LF_0LB1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_0LD1LE_0RG1RF_0RB1RG_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_20 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD0LB_0RA1LB_0RF1RG_1RC0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD0RB_0LA1RB_0LF1LG_1LC0LC_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_21 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RD0RD_0RE0RG_0LF0LB_1LG---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RF_1LD0LD_0LE0LG_0RF0RB_1RG---_0LA1RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RG_0LF1LE_0RG1RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LG_0RF1RE_0LG1LD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6605_23 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_1LB0LF_1LE1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_1RB0RF_1RE1RF_1RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6605_24 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_0RA1LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_0LA1RD_0RG1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
