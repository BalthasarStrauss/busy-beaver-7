(* CTL7D_6267.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6267) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB1LE_1RF0RG_1LG1LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB1RE_1LF0LG_1RG1RD_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RD_0RF0LG_0RB1RD_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LD_0LF0RG_0LB1LD_1RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG0LD_1LE1LF_1RA1LB_0LB---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG0RD_1RE1RF_1LA1RB_0RB---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_03 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RA_0RA0LE_1LF0LD_0LD1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LA_0LA0RE_1RF0RD_0RD1RB_---1LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RA_1LA1LE_0RF0LD_0RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LA_1RA1RE_0LF0RD_0LG1LC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_05 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_0RA1LE_0LF1LG_1RD0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD0LA_0LA1RE_0RF1RG_1LD0RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_06 : ~halts (TM_from_str "1RB0RE_0RC0RB_0RD0LG_1LE1RF_0LE1RD_0RB---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_0LD0RG_1RE1LF_0RE1LD_0LB---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_07 : ~halts (TM_from_str "1RB0RE_1LB1RC_1LG1LD_---1LE_1RA0LF_1RG0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_1RG1RD_---1RE_1LA0RF_1LG0RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_08 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LC0LD_0LD1RA_0RF0RE_1RG0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RC0RD_0RD1LA_0LF0LE_1LG0RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_09 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1RD_1RF0LE_---1RB_1LG1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1LD_1LF0RE_---1LB_1RG1RF_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RB0LE_1LF1LG_1RB1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LB0RE_1RF1RG_1LB1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_11 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD---_0RE1LA_1LG0RF_0RD0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1RD---_0LE1RA_1RG0LF_0LD0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB1LD_1RD1RE_0RG1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB1RD_1LD1LE_0LG1LA_0LG---_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RA1LE_1LF0LC_1LA0RG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1LA1RE_1RF0RC_1RA0LG_0RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_14 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD1RD_1LE1LD_0RA0LE_1LD1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD1LD_1RE1RD_0LA0RE_1RD1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6267_15 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LB---_0RA1LF_1LA1LC_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE1RD_1RB---_0LA1RF_1RA1RC_0RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_16 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1LD_0LC0LB_0RF1LD_0RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RE1RD_0RC0RB_0LF1RD_0LA1LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_17 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_18 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD0LG_1RE0LA_1LE0LF_0LA---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD0RG_1LE0RA_1RE0RF_0RA---_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_19 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LE0LD_0RE0RG_1LF1RD_1LA---_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_0RE0RD_0LE0LG_1RF1LD_1RA---_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_20 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA1LG_1RB0RF_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA1RG_1LB0LF_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_21 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RG_1LE0LA_0LF0RD_1LG0LD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LG_1RE0RA_0RF0LD_1RG0RD_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_22 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LF1LA_0LE0RB_0LG0RB_1RE---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RF1RA_0RE0LB_0RG0LB_1LE---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6267_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_1LE1LB_1LE0LF_---0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RA_1RE1RB_1RE0RF_---0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6267_24 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0LE_---0RB_0RF0LC_1RG1RF_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_0RA0RE_---0LB_0LF0RC_1LG1LF_1RE1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
