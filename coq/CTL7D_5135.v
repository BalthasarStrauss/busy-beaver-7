(* CTL7D_5135.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5135) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5135_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LB_0RE1LF_1LB1RF_1LG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RB_0LE1RF_1RB1LF_1RG1LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LG_0RF---_0LD0RD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LA0RG_0LF---_0RD0LD_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LC_1LE1LB_1RF0LD_---1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RC_1RE1RB_1LF0RD_---1LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_03 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LE1LD_0LB1LC_1RA0LF_1RD0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RE1RD_0RB1RC_1LA0RF_1LD0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_1RF0LG_1LA---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_1LF0RG_1RA---_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD1LD_1LA1RG_0RF0LF_0RC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD1RD_1RA1LG_0LF0RF_0LC---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_06 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD1LG_---1LE_1RA1LF_0RG0LB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_0RD1RG_---1RE_1LA1RF_0LG0RB_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_0LA0LE_0LF1LD_0LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_0RA0RE_0RF1RD_0RG0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_08 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_1LF1LE_1LD0LB_0RG0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB---_1RF1RE_1RD0RB_0LG0RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_09 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LC_1RE0RC_1LB0RG_0LE---_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RA_1LD0RC_1LE0LC_1RB0LG_0RE---_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_10 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RD0LC_1RE0RC_1LB0RG_0LA1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_1LD0RC_1LE0LC_1RB0LG_0RA1RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_11 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LF0RD_1RE---_0RB1RC_1RA0LB_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RF0LD_1LE---_0LB1LC_1LA0RB_1RB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_12 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LB_0RE0RA_---1RA_0LA1RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RB_0LE0LA_---1LA_0RA1LG_0LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5135_13 : ~halts (TM_from_str "1RB0RF_1LC---_0LE0LD_1LC0RB_1LF0LD_1RG1RF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE0RD_1RC0LB_1RF0RD_1LG1LF_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0LA_1LC1LB_1RG0RG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0RA_1RC1RB_1LG0LG_0RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5135_15 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_1RG1RE_1LB1RC_1LF1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_1LG1LE_1RB1LC_1RF1RB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5135_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0LD_0LC0LA_0RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0RD_0RC0RA_0LD0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_0LF1LB_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_0RF1RB_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_1RB1LB_0RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_1LB1RB_0LG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_1RB1LB_0RG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_1LB1RB_0LG1LB_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_---1LD_0RE0LA_1LC0LF_1RA0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---1RD_0LE0RA_1RC0RF_1LA0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_21 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_0RE0LB_0LF1RA_1LG0RF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD---_0LE0RB_0RF1LA_1RG0LF_1RD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_22 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0LA0LF_0LD1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0RA0RF_0RD1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_23 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1LB_0LE0LC_1RE0RA_0RG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1RB_0RE0RC_1LE0LA_0LG0RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5135_24 : ~halts (TM_from_str "1RB0RF_1RC1LG_0LD---_0LB1LE_0LF1LD_1RA0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_0RD---_0RB1RE_0RF1RD_1LA0RG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
