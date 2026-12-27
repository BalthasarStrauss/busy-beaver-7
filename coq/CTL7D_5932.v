(* CTL7D_5932.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5932) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_00 : ~halts (TM_from_str "1RB0LE_1LC---_0RD0RC_1LE1RD_0LF1RG_1LB1LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LD0LC_1RE1LD_0RF1LG_1RB1RG_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0LE_0RG0LF_0LC1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0RE_0LG0RF_0RC1RG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_02 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RD0RC_1LA1RC_1LB1LF_---0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1LD0LC_1RA1LC_1RB1RF_---0RG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_03 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LG1LD_1RA0RE_1LB1RF_1RE0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_0RG1RD_1LA0LE_1RB1LF_1LE0LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5932_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LB1RD_0RF1LA_1RF0LA_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0RB1LD_0LF1RA_1LF0RA_0LC0LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_05 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RE0LD_1LC1LF_---0RA_0RE0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LE0RD_1RC1RF_---0LA_0LE0RG_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RD1LC_---1RE_0RF0LC_0RG1LF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LD1RC_---1LE_0LF0RC_0LG1RF_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_07 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RE_0LD1LA_1LF0RB_1RA0LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LE_0RD1RA_1RF0LB_1LA0RG_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5932_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RC_1LA1RD_1LF0LE_1LD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LC_1RA1LD_1RF0RE_1RD1RG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_09 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LF_0LD1RA_0RC0RE_1LG1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1RF_0RD1LA_0LC0LE_1RG1RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RC_1LA0LB_0LE1RA_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LC_1RA0RB_0RE1LA_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_11 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1LF_0LD1RA_0RC0RE_1LG1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1RF_0RD1LA_0LC0LE_1RG1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5932_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD1RD_0RE1LA_1RF0LG_1RB---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0RD1LD_0LE1RA_1LF0RG_1LB---_0RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1LF1LE_---0RC_0RB1LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_1RF1RE_---0LC_0LB1RF_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_14 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD1LF_1LE1LB_1RF0LD_0RB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD1RF_1RE1RB_1LF0RD_0LB0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_15 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LD1LC_1RE0LC_1RF---_0RB1RG_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_16 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD0LB_---1LE_1LG1RA_1LD1RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD0RB_---1RE_1RG1LA_1RD1LA_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1LG_1RG0LF_0LC0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA1RG_1LG0RF_0RC0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1RA_1RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1LA_1LB1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_0RD1LA_1RA1RA_1RB0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_0LD1RA_1LA1LA_1LB0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_20 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RA_0RB0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LA_0LB0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_21 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LB_0RF0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RB_0LF0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_22 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0RB0LG_1LD0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LB1RE_0LB0RG_1RD0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_23 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD1RB_---1LE_1LG1RF_0LB0RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD1LB_---1RE_1RG1LF_0RB0LF_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5932_24 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD---_1LE0LG_1LA1LE_0LD0RC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD---_1RE0RG_1RA1RE_0RD0LC_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
