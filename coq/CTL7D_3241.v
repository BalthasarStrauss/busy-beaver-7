(* CTL7D_3241.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3241) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RF1LD_1LE1LG_0RF0LD_---1RA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LF1RD_1RE1RG_0LF0RD_---1LA_1LF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_01 : ~halts (TM_from_str "1RB1LE_1LC1LE_1LA0RD_1RC1LD_1LF0LG_---1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1RA0LD_1LC1RD_1RF0RG_---1LB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_---1LA_0RG1RB_1LE0LF_0LD1LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_---1RA_0LG1LB_1RE0RF_0RD1RF_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD0LB_0RE0RC_1LF0LC_1LA1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD0RB_0LE0LC_1RF0RC_1RA1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_04 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_0RE0LA_1RF0LD_1LG0LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0LB_0LE0RA_1LF0RD_1RG0RE_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1LD_1RE0RF_0LF0RA_1LG0LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1RD_1LE0LF_0RF0LA_1RG0RA_0RD1LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_06 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RC_1LE0LF_1LA0LD_0LG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_0LD1LC_1RE0RF_1RA0RD_0RG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_0LA1LD_0RG0LF_0LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_0RA1RD_0LG0RF_0RG0RA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RB0LA_0LC---_0LG0RD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RF_1LB0RA_0RC---_0RG0LD_0LE1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_09 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LD_1RF1RA_0LD0LA_0RG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RD_1LF1LA_0RD0RA_0LG1RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_10 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RA_0LE0LD_1RF1LG_0RB---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1LA_0RE0RD_1LF1RG_0LB---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LC_1RE1RG_1RF0RA_0LB0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RC_1LE1LG_1LF0LA_0RB0LA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LC_1RE1RG_1RF1LF_0LB0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RC_1LE1LG_1LF1RF_0RB0LA_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD1RC_1LE0LG_1LA0LD_---0RC_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD1LC_1RE0RG_1RA0RD_---0LC_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_14 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RB_---0LA_1LF0LD_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LB_---0RA_1RF0RD_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_15 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RG_---1RE_0RD0LF_1RG1LA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LG_---1LE_0LD0RF_1LG1RA_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3241_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0LE_1LA1RF_0RD0LC_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1LD0RE_1RA1LF_0LD0RC_1LG0LC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_17 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3241_18 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1LA_1LA0RA_0LF1LG_---1LC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1RA_1RA0LA_0RF1RG_---1RC_0LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_19 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RF1RD_1LE1RA_1LB1LE_0LG0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RB_1LF1LD_1RE1LA_1RB1RE_0RG0LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_20 : ~halts (TM_from_str "1RB1LF_0LC0LD_---0RD_0RE1RD_1LF1LG_1LA0LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RD_---0LD_0LE1LD_1RF1RG_1RA0RE_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_21 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1LD_1LB0LC_1RF0RD_0LG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1RD_1RB0RC_1LF0LD_0RG0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_22 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD0LC_1RE---_1LA0RC_1LB1LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_0LD0RC_1LE---_1RA0LC_1RB1RA_0RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_23 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RD_1LE0RG_1LF0LB_1LG1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LD_1RE0LG_1RF0RB_1RG1RD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3241_24 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0LF_1RE0LA_1LA0RG_1LC1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_0LD0RF_1LE0RA_1RA0LG_1RC1RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
