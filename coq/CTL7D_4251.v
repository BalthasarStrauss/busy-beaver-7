(* CTL7D_4251.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_00 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD0RG_1LE1LD_0LF0LE_1LG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD0LG_1RE1RD_0RF0RE_1RG1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_01 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LD_1RA1LE_0LF1LC_1LD0LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RD0RD_1LA1RE_0RF1RC_1RD0RF_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_02 : ~halts (TM_from_str "1RB0RG_0LC0LF_0RF1RD_1LE1RC_1LF1LE_1RA0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_0LF1LD_1RE1LC_1RF1RE_1LA0RD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_03 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RF_1LE1LD_1LF0LD_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0LF_1RE1RD_1RF0RD_1LA0RC_---0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4251_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RF_0LE0LD_1RA1LD_1RA---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LF_0RE0RD_1LA1RD_1LA---_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4251_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RG_1LE---_1RB0LF_1LE0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LG_1RE---_1LB0RF_1RE0RE_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_06 : ~halts (TM_from_str "1RB0RG_0RC1LB_1RD1LC_1RE1LF_1LB0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RB_1LD1RC_1LE1RF_1RB0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_07 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1LF_1LE1LA_---0LF_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD1RF_1RE1RA_---0RF_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4251_08 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA0RE_1LE0RE_1RA0LF_0LD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RA0LE_1RE0LE_1LA0RF_0RD0RF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4251_09 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0RA_1RE1LF_1LD1RB_0LC0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0LA_1LE1RF_1RD1LB_0RC0RD_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_10 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD1RD_0LE1RA_1LB1LE_---1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD1LD_0RE1LA_1RB1RE_---1RG_1LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_11 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1LD_1LE1LC_1LF0LA_1RA0LE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RD1RD_1RE1RC_1RF0RA_1LA0RE_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_12 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RB1LA_1RE0LC_1RF---_1RA0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0LB1RA_1LE0RC_1LF---_1LA0RG_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_---1LD_1LE1RA_0LF0LE_1RF1RB_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_---1RD_1RE1LA_0RF0RE_1LF1LB_1LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4251_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LD_1LE0LB_1LF1LB_1RE---_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RD_1RE0RB_1RF1RB_1LE---_0LD1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_15 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LF1RD_0RC1LE_---1LA_0LA---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RF1LD_0LC1RE_---1RA_0RA---_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_16 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD0LC_0LE0RA_0LF1RA_1RF1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RD0RC_0RE0LA_0RF1LA_1LF1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_17 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB1LD_1RC0LE_1RF0LD_1RA---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LB1RD_1LC0RE_1LF0RD_1LA---_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_18 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RB1RD_1LA1LD_0LE1RF_1RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0LB1LD_1RA1RD_0RE1LF_1LA0LC_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_19 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_1RF1LD_1RB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_1LF1RD_1LB0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_20 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1RE0LE_1RF0LB_0LA1LA_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1LE0RE_1LF0RB_0RA1RA_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_21 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RE0LD_0LB1LB_---1LF_1RA0RC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LE0RD_0RB1RB_---1RF_1LA0LC_0LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_22 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1LD_1RE1LD_0LB1LE_1LG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1RD_1LE1RD_0RB1RE_1RG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_23 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1LE1LD_0LB0RC_1LG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1RE1RD_0RB0LC_1RG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4251_24 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LA1RB_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RA1LB_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
