(* CTL7D_5265.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5265) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LF0RD_1RG1RE_1LB1RD_0RE1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RF0LD_1LG1LE_1RB1LD_0LE1RA_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE1LD_1LC0LC_0RA0LE_0RA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RE1RD_1RC0RC_0LA0RE_0LA1LF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_02 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE1LD_0LA0LA_0LD0LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE1RD_0RA0RA_0RD0RG_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1RA0RE_1LC---_1RD1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1LA0LE_1RC---_1LD1RG_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RD---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LD---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_0LF1LD_1RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_0RF1RD_1LB0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_1RD1LD_1RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_1LD1RD_1LB1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5265_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_---0RE_0LA1LF_1LE1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LA_---0LE_0RA1RF_1RE1RA_1RF0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_0RC1RE_0LB1LA_1LD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LA_0LC1LE_0RB1RA_1RD0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_1RF1RE_0LB1LA_1LD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LA_1LF1LE_0RB1RA_1RD0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5265_10 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LD1LC_0LE0LA_1LF---_1RB0RB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LG_1RD1RC_0RE0RA_1RF---_1LB0LB_1LF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_0RD---_1RE1RF_0LF1RC_1LD1LA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0LD---_1LE1LF_0RF1LC_1RD1RA_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_0LE1LD_0RA1RC_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_0RE1RD_0LA1LC_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_13 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LA1RD_0RD0RE_1LF1LA_0LF1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RA1LD_0LD0LE_1RF1RA_0RF1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE0LD_1LE0LC_1RF---_1RB1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE0RD_1RE0RC_1LF---_1LB1RG_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA0RB_1LF0RC_1LB---_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA0RD_1LA0LB_1RF0LC_1RB---_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5265_16 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RF0LD_1LE0RB_0LC0LA_1LA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LF0RD_1RE0LB_0RC0RA_1RA1LD_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_17 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RC0LB_0RD0RE_1LF1LC_0LF1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LC0RB_0LD0LE_1RF1RC_0RF1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5265_18 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE1LD_1RC0LE_0LD1LA_1RB0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE1RD_1LC0RE_0RD1RA_1LB0LA_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD1RD_1RA0RE_1LF---_0LD1LA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD1LD_1LA0LE_1RF---_0RD1RA_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_0LF0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_0RF0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_21 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_1LG1LE_1RB0LF_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LB_1RG1RE_1LB0RF_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_1LG1LE_1RB0LF_1RC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LB_1RG1RE_1LB0RF_1LC0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_23 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LC_0LB1RF_1RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RC_0RB1LF_1LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5265_24 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RD1RC_1RE0LB_1RF0RG_1LF0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LD1LC_1LE0RB_1LF0LG_1RF0RA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
