(* CTL7D_5570.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5570) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_00 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_0RC0LE_1LF1LE_0LG1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_0LC0RE_1RF1RE_0RG1LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5570_01 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RG_1RF1LE_1LD0LE_---0RA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LG_1LF1RE_1RD0RE_---0LA_0RB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_0RA1LF_0LA---_0LB1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LC_0LA1RF_0RA---_0RB1RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_1RG0RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5570_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA0LD_1LA0RB_1RF0LC_---1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA0RD_1RA0LB_1LF0RC_---1LG_0LF0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LA1LG_0LE1RF_0RB0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LF_1RA1RG_0RE1LF_0LB0LG_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LA1RF_1LC0LE_0LG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LF_1RA1LF_1RC0RE_0RG1LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RD_0RE1RD_1LF1LA_1LE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD0LD_0LE1LD_1RF1RA_1RE0LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0LF_0LA0RD_1LG1LF_---0LA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0RF_0RA0LD_1RG1RF_---0RA_1RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0RF0LA_1LB0LG_0RE0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LC_0LF0RA_1RB0RG_0LE0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_0RE0LA_0LF0RG_0LC---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LA_0LE0RA_0RF0LG_0RC---_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_0LG1LA_1LF0LD_1LA1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_0RG1RA_1RF0RD_1RA1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_12 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1LE1RE_0LC1RA_0LG0LF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LB_1RE1LE_0RC1LA_0RG0RF_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_13 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RG_0LD1RA_1LE0RF_---1LB_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD0LG_0RD1LA_1RE0LF_---1RB_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1LC_1RE0RB_1LA---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1RC_1LE0LB_1RA---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_15 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD1LE_1LB---_0LE1RA_1LA1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD1RE_1RB---_0RE1LA_1RA1RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_16 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1RA_1LA0RE_0LG---_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1LA_1RA0LE_0RG---_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_17 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RA0LD_0RD1RE_1LA0RF_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1LA0RD_0LD1LE_1RA0LF_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_18 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0LD_0RD0RB_0RA0LG_1LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0RD_0LD0LB_0LA0RG_1RA0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LA1LB_0RC0RA_0RE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1RA1RB_0LC0LA_0LE0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_20 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RC_1RB1LE_1LA0LD_1RG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LC_1LB1RE_1RA0RD_1LG0LB_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_21 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LD0RB_0LE1RA_0RG0RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD---_1RD0LB_0RE1LA_0LG0LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_22 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RG_0LE1RE_0RE1LA_---0LC_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LG_0RE1LE_0LE1RA_---0RC_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5570_23 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LC0RD_1LE0RA_1LF---_1RD1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RC0LD_1RE0LA_1RF---_1LD1RG_1RF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5570_24 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RD1LB_0LE1RC_1RA0RF_0RD---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1LD1RB_0RE1LC_1LA0LF_0LD---_0LF0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
