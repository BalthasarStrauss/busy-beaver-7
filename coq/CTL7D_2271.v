(* CTL7D_2271.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2271) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_00 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LF_1RE1LC_0LB1LF_1LE0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RF_1LE1RC_0RB1RF_1RE0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2271_01 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD1RE_1LB0RA_0RF1RB_1LD0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_0LD1LE_1RB0LA_0LF1LB_1RD0RF_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_02 : ~halts (TM_from_str "1RB1RG_1LB0RC_1RE0RD_1LA1LD_1LF---_1LD0LG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0LC_1LE0LD_1RA1RD_1RF---_1RD0RG_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LD_0LE0LC_1RF0RB_0RA1LA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RD_0RE0RC_1LF0LB_0LA1RA_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_04 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RE1LD_1LB1LF_1RB1RE_0RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LE1RD_1RB1RF_1LB1LE_0LC0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LA0RD_1RF1LE_0LD0LE_1RC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RA0LD_1LF1RE_0RD0RE_1LC0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LC_1RD1LE_1LC0RF_---1LA_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RD0RC_1LD1RE_1RC0LF_---1RA_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RB1LD_1LE1LD_0RF0LE_0LB1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LB1RD_1RE1RD_0LF0RE_0RB1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD1RC_1LE0RD_1RB0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD1LC_1RE0LD_1LB0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LG_0RA1LF_1RC---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RG_0LA1RF_1LC---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_10 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LD1LB_1RE1LD_0RF0LC_1RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0RD1RB_1LE1RD_0LF0RC_1LA0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2271_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE0LC_1RF0LA_1RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1LE0RC_1LF0RA_1LA0LE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1LA1RF_0RF---_1LG1LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1RA1LF_0LF---_1RG1RF_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF1LC_0RD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF1RC_0LD0LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1LC_0LE0LG_0RA---_1RA0LF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1RC_0RE0RG_0LA---_1LA0RF_1RC0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_15 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_1LC0LD_1RA1RF_0RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_1RC0RD_1LA1LF_0LE1LE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1RD_0LE1LD_1RF0LE_0RA---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1LD_0RE1RD_1LF0RE_0LA---_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2271_17 : ~halts (TM_from_str "1RB1RG_1LC1LF_---1RD_0RF0LE_1RF1LE_1RA0LB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_---1LD_0LF0RE_1LF1RE_1LA0RB_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0LC0LF_1RA0RE_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0RC0RF_1LA0LE_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_19 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RB0LD_1LC1LE_0RF1LG_---1RE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LB0RD_1RC1RE_0LF1RG_---1LE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_20 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RG1LD_0LE0LC_1RF0LD_1RA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LG1RD_0RE0RC_1LF0RD_1LA---_0LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_21 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RG_0RA0LE_0LD1LF_0LA1LF_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1LG_0LA0RE_0RD1RF_0RA1RF_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_22 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1RF1LC_1RA0LF_0LD1LA_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_1LF1RC_1LA0RF_0RD1RA_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2271_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RD_1RA0LE_0LF0LD_1LC1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LD_1LA0RE_0RF0RD_1RC1RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2271_24 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LE_1LB1LD_1LF0RF_---1RA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1RE_1RB1RD_1RF0LF_---1LA_1LE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
