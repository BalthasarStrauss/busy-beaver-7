(* CTL7D_3327.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3327) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LB_1LE1LG_1RF0LB_1RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1RB_1RE1RG_1LF0RB_1LG0LA_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LE_1LA1LG_1RA1RB_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RE_1RA1RG_1LA1LB_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1LA_0LF1RA_1RG0LC_---0RE_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1RA_0RF1LA_1LG0RC_---0LE_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RB1RC_1LA1RA_1RF0LG_1RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LB1LC_1RA1LA_1LF0RG_1LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3327_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RD1LA_1RG1RB_1RF1LF_0LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LD1RA_1LG1LB_1LF1RF_0RC0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD1LC_1LE0RE_1RF0LC_---0RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD1RC_1RE0LE_1LF0RC_---0LG_1LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_06 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RD_1LD0RA_0RF0LA_1LG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LD_1RD0LA_0LF0RA_1RG1LF_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RE_0LA0LG_0RF0LA_1RA0LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LE_0RA0RG_0LF0RA_1LA0RA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_08 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_1LC0RF_0LA0LE_1RD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_1RC0LF_0RA0RE_1LD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD---_1LA0LE_0LF0RF_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD---_1RA0RE_0RF0LF_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_1LA0LA_1RB1RG_0RD1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LF_1RA0RA_1LB1LG_0LD1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_0RD0RF_1LE0RB_0LA0LE_1RD1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0LD0LF_1RE0LB_0RA0RE_1LD1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_0LA1LD_0RF0LF_1LG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_0RA1RD_0LF0RF_1RG0RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LE_1LB1RA_0LF0LG_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1RE_1RB1LA_0RF0RG_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_14 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LC1LD_1RF1LE_1RF0LG_---0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RC1RD_1LF1RE_1LF0RG_---0LE_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_15 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1RA_1LA1RD_---1LF_0LG0LA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1LA_1RA1LD_---1RF_0RG0RA_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_16 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RD_1RB0LE_1LG1LF_1LC---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LD_1LB0RE_1RG1RF_1RC---_1RA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RC_---1LA_1RF1LG_0RB0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LC_---1RA_1LF1RG_0LB0RF_1LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_18 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3327_19 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_---0LA_1LB1LC_0LC0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_---0RA_1RB1RC_0RC0LG_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_20 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_21 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_22 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_23 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3327_24 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA0LF_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA0RF_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
