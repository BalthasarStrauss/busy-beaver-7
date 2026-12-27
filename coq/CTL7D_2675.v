(* CTL7D_2675.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2675) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_00 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0RG_1RE---_1LF1RC_1RE1LA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD0LG_1LE---_1RF1LC_1LE1RA_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2675_01 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RE_1LB1LG_1LA0RB_1LD1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LE_1RB1RG_1RA0LB_1RD1RD_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_02 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0LG_0LE0RA_0RB1LF_1LB0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0RG_0RE0LA_0LB1RF_1RB0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_03 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE1LD_1RE0LF_1RG1LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE1RD_1LE0RF_1LG1RA_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD---_1RE1LA_1LD0LF_1RC0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD---_1LE1RA_1RD0RF_1LC0RA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_1RE1LA_1LD---_1LA0RF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_1LE1RA_1RD---_1RA0LF_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RD_0RE0RG_1LF---_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LD_0LE0LG_1RF---_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_07 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD1RD_0RE0RF_1LF---_1LA0LA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0RD1LD_0LE0LF_1RF---_1RA0RA_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_08 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1LG1RA_0RD1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1RG1LA_0LD1RC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_09 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RD_0LE1RG_1RA1LF_0LD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LD_0RE1LG_1LA1RF_0RD0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2675_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LC_1LE1LA_---0RA_1RC1RF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0RC_1RE1RA_---0LA_1LC1LF_1LB0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_11 : ~halts (TM_from_str "1RB0LF_1LC---_1RB0LD_1LE0LC_0RF1LD_1LD1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LB0RD_1RE0RC_0LF1RD_1RD1LG_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_12 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_---1RE_1LF1RE_1LC0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_---1LE_1RF1LE_1RC0RG_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF1LD_1RE0LE_0LG1RC_1RD0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF1RD_1LE0RE_0RG1LC_1LD0RD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RG1LD_1LE---_1RA0LC_1LA0LC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LG1RD_1RE---_1LA0RC_1RA0RC_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0RB1RE_0RG0LA_1LB---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0LB1LE_0LG0RA_1RB---_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LA---_1LG0LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LB1RA_1RA---_1RG0RD_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LE1LA_0LF1RG_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RE1RA_0RF1LG_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA0LC_1LC1RA_0LG0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA0RC_1RC1LA_0RG0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC1LD_1LC1LE_1RB1LA_1LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LC1RD_1RC1RE_1LB1RA_1RE0RG_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_21 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD0LB_1RE1RD_0LA0RC_---1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD0RB_1LE1LD_0RA0LC_---1RG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_22 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LA0RD_1RC0LE_1LD0RG_1RA---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1RA0LD_1LC0RE_1RD0LG_1LA---_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_23 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LA1LD_0LB1LC_---0RF_0RG1RF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1RA1RD_0RB1RC_---0LF_0LG1LF_0RA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2675_24 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RA1RD_1RE1RD_1LF1LG_1LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LA1LD_1LE1LD_1RF1RG_1RA0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
