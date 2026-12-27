(* CTL7D_4036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4036) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4036_00 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LF1RD_0RE---_1RC1LA_0RB0LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1RF1LD_0LE---_1LC1RA_0LB0RF_1RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4036_01 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RA_0RE0RF_1LE0LF_0LA0LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LA_0LE0LF_1RE0RF_0RA0RF_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4036_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0RF_1RE1RC_1LF0RA_1RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD0LF_1LE1LC_1RF0LA_1LA0RE_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_0LE1LD_1LA1RF_1RC---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_0RE1RD_1RA1LF_1LC---_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE1RF_0LA0LF_0RB---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1RG_1RE1LF_0RA0RF_0LB---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LA_0LE1LF_1RA1LD_1LE---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RA_0RE1RF_1LA1RD_1RE---_0RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4036_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0RB_1LE1LG_0LA1LF_0LB---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0LB_1RE1RG_0RA1RF_0RB---_1RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RA_1LE1LC_1RC1LF_0LD---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0LA_1RE1RC_1LC1RF_0RD---_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RF_1RB0LE_1LF1RD_0LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LF_1LB0RE_1RF1LD_0RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD---_1LE1LG_1LD1LA_1RA1RF_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD---_1RE1RG_1RD1RA_1LA1LF_0RE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_10 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LA_1LB0RB_0LF0LB_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RA_1RB0LB_0RF0RB_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_11 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_1LE1RB_1LA1RF_1LF0RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0RD---_1RE1LB_1RA1LF_1RF0LD_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_12 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LF1RD_0RB1LE_1LA0LC_---1LE_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RF1LD_0LB1RE_1RA0RC_---1RE_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_13 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD1LB_0RE1RD_1RF---_1LG1RA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_0LD1RB_0LE1LD_1LF---_1RG1LA_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_14 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD0LB_1LD1RE_1LF1RB_---0RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1LD0RB_1RD1LE_1RF1LB_---0LG_1RE0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_15 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RB1RD_1LG1RE_1RF---_0RB0RC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LB1LD_1RG1LE_1LF---_0LB0LC_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_16 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LD1LC_1LA0LC_0RB0RF_1RE1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RD1RC_1RA0RC_0LB0LF_1LE1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_17 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LE1LD_1LC1LE_0LF0RF_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RE1RD_1RC1RE_0RF0LF_1LA0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_18 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RD0LD_1LE0LF_1LA0LE_0RA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LD0RD_1RE0RF_1RA0RE_0LA---_0RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_19 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RF0LE_1LD1LE_1RB1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LF0RE_1RD1RE_1LB1LF_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_20 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_1RE0RC_0RF0RA_1LB1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RB_1LE0LC_0LF0LA_1RB1RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LE1LD_0RB1LA_1LA---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RE1RD_0LB1RA_1RA---_1RC0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_22 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RF1LA_1RA0RE_0RC---_0LC1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LF1RA_1LA0LE_0LC---_0RC1LA_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_23 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LE_1RE0RG_1LF1RG_1LC0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RE_1LE0LG_1RF1LG_1RC0RF_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4036_24 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD1LF_1RE---_1LC0RF_0LC1RB_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD1RF_1LE---_1RC0LF_0RC1LB_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
