(* CTL7D_3540.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3540) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_00 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0RD_1LE1LD_1RA0LE_1RG0LE_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RF0LD_1RE1RD_1LA0RE_1LG0RE_0RD1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_01 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LE0LD_1RE0RF_1RF0LD_1LC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_0RE0RD_1LE0LF_1LF0RD_1RC0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_02 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RD1LB_1RE1LF_1LC0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_1LD1RB_1LE1RF_1RC0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_03 : ~halts (TM_from_str "1RB0RC_0RC1LB_1RD1LC_1RE1LF_1LB0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RB_1LD1RC_1LE1RF_1RB0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_04 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD0LD_1RE1LG_1LF0LA_1RD0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD0RD_1LE1RG_1RF0RA_1LD0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_05 : ~halts (TM_from_str "1RB0RC_1LA---_1LG1LD_0LE0RE_1RF0LF_1RG1LA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RG1RD_0RE0LE_1LF0RF_1LG1RA_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_06 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB0LD_1LE0RD_1LF0LE_0RF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB0RD_1RE0LD_1RF0RE_0LF0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_08 : ~halts (TM_from_str "1RB0RC_1LA1RA_---1LD_1LE0LE_1RF0LD_0LB0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_---1RD_1RE0RE_1LF0RD_0RB0LG_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_09 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LB_1RE1RA_0RG0RF_0RD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RB_1LE1LA_0LG0LF_0LD1RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_10 : ~halts (TM_from_str "1RB0RC_1LC0LB_0LD0LB_1LE0RA_0RF1RE_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_0RD0RB_1RE0LA_0LF1LE_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_11 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1LD_0LE0LE_0RA1RF_0RB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1RD_0RE0RE_0LA1LF_0LB1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_12 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1LD_0RB0LE_0RA1RF_0RB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1RD_0LB0RE_0LA1LF_0LB1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_13 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RE0LD_0RE1LB_1RF1RA_0LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LE0RD_0LE1RB_1LF1LA_0RE0LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_14 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RD0LB_1RA1LD_1LB0LF_1RB1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LD0RB_1LA1RD_1RB0RF_1LB1RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_15 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA1RD_0RE0LD_1LB0RF_1RA---_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA1LD_0LE0RD_1RB0LF_1LA---_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_16 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LG_1LF0LB_1RA1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RG_1RF0RB_1LA1RD_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_17 : ~halts (TM_from_str "1RB0RC_1LC0RD_0RG1LD_0RE0LF_0LG1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_0LG1RD_0LE0RF_0RG1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_18 : ~halts (TM_from_str "1RB0RC_1LC0RF_---0LD_1LE1RE_1LA0LG_0RD1RA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_---0RD_1RE1LE_1RA0RG_0LD1LA_0LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_19 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RD1LB_0RG0LE_1RF1LA_0RB0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LD1RB_0LG0RE_1LF1RA_0LB0LD_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3540_20 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_0LE---_1LF0LC_0RG0RC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LF0RD_0RE---_1RF0RC_0LG0LC_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_21 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LC0LD_1LE1RF_0RF0LF_1LA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RC0RD_1RE1LF_0LF0RF_1RA1RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_22 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RC_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LC_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_23 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD1RE_1LA0LC_1LD0RA_1LF1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD1LE_1RA0RC_1RD0LA_1RF1LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3540_24 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
