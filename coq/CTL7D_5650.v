(* CTL7D_5650.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5650) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5650_00 : ~halts (TM_from_str "1RB0RB_0LC1LF_1RF1LD_1RC0LE_0LB---_0RG0RD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RF_1LF1RD_1LC0RE_0RB---_0LG0LD_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_01 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1LD_0RE1LF_1LF1RE_1LD1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RB1RD_0LE1RF_1RF1LE_1RD1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_02 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0RB_0LD1RA_1LF---_0LG0RC_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD0LB_0RD1LA_1RF---_0RG0LC_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0LA1LF_0LG1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RB1LC_0RA1RF_0RG1RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_04 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LB0LF_0LA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RB_1RB1LC_0RB0RF_0RA0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_05 : ~halts (TM_from_str "1RB0RB_0RC1LF_0LD0LE_0LE---_0RE1LA_1LG1RF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_0RD0RE_0RE---_0LE1RA_1RG1LF_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_06 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RA---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_0LA---_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_07 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LG_1LF1LC_0RA---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RG_1RF1RC_0LA---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_08 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LG_1LF1LC_1RD---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RG_1RF1RC_1LD---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_09 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LE_1RC0RG_1LC1LF_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RE_1LC0LG_1RC1RF_1LA0RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_10 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1LE_1LC0RA_1LF0RG_0LG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1RE_1RC0LA_1RF0LG_0RG1RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_11 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LE_0LE0LD_0RA0LF_1LE1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD0RE_0RE0RD_0LA0RF_1RE1RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_12 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RF0LD_0LE0LC_1LC1LB_0RG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LF0RD_0RE0RC_1RC1RB_0LG1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_13 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LC1RA_1LD0RE_---0RF_1LA0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RC1LA_1RD0LE_---0LF_1RA0LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_14 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LD0LB_1RA0RA_0RF0LF_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RD0RB_1LA0LA_0LF0RF_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_15 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE1LD_1LC1LF_0RA0LG_0LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE1RD_1RC1RF_0LA0RG_0RD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_16 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LG0LD_1RE---_0LB0RF_1LB0RE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RG0RD_1LE---_0RB0LF_1RB0LE_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_17 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1LC_0LC1RE_---1RA_1LG1RG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1RC_0RC1LE_---1LA_1RG1LG_0LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_18 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RA_1LD0RB_0RF0RC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LA_1RD0LB_0LF0LC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5650_19 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RF_1LE1LD_0RA0LD_0RG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1LF_1RE1RD_0LA0RD_0LG1LA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_20 : ~halts (TM_from_str "1RB0RC_0LC1LA_1RD1LB_1RE---_1LG1RF_1RC0RB_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RA_1LD1RB_1LE---_1RG1LF_1LC0LB_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_21 : ~halts (TM_from_str "1RB0RC_0LC1RA_0RA1LD_0LE0LF_1LB1LG_1RB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_0LA1RD_0RE0RF_1RB1RG_1LB1RC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_22 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LA0RE_1LD0RA_0RF0RD_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_1RA0LE_1RD0LA_0LF0LD_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_23 : ~halts (TM_from_str "1RB0RC_0RC0RE_0RD0RB_1RE---_1LF0RC_1LE1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_0LD0LB_1LE---_1RF0LC_1RE1RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5650_24 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD1RC_1LE1LF_1RE0RA_0LB0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD1LC_1RE1RF_1LE0LA_0RB0RD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
