(* CTL7D_1871.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1871) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RD_0LE---_1RA1LA_1LE1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LD_0RE---_1LA1RA_1RE1LG_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RE_0LA---_1RF0LA_1RB1RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LE_0RA---_1LF0RA_1LB1LA_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LC_1LE1RA_0RC0LF_1LD1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RC_1RE1LA_0LC0RF_1RD1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_03 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LE0LA_1LF0LC_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RA_1RE0RA_1RF0RC_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_04 : ~halts (TM_from_str "1RB0LE_1LB1RC_0LF0RD_1LE1RG_1LA0LA_---0RA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0RF0LD_1RE1LG_1RA0RA_---0LA_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_05 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1RC_1LA0RF_1LC0LA_1RB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1LC_1RA0LF_1RC0RA_1LB1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_06 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LG1RD_0RB1LA_1RD0LD_0RE---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_0RG1LD_0LB1RA_1LD0RD_0LE---_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_07 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD1LC_1LA0RC_1LB1LG_0LA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD1RC_1RA0LC_1RB1RG_0RA0LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA0LD_1RE1LG_1RF0RC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RA0RD_1LE1RG_1LF0LC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF0LD_1RE0LA_0RB1LC_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF0RD_1LE0RA_0LB1RC_0LB1RG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD0LB_0RA1LE_1RD0LF_1RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD0RB_0LA1RE_1LD0RF_1LE1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1871_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD0LC_0RE1RF_0LB1RA_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD0RC_0LE1LF_0RB1LA_0LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_12 : ~halts (TM_from_str "1RB0LE_1LC1LA_---1LD_1LE1RD_0LF1LB_1RG1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RA_---1RD_1RE1LD_0RF1RB_1LG1RF_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LB_1LA0RD_0LF0RE_0LA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1RB_1RA0LD_0RF0LE_0RA1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RE0LD_1LE---_0LF0RC_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LE0RD_1RE---_0RF0LC_0LA0RC_0LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_15 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1RF_1LE0LA_1LA0RC_0RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD1LF_1RE0RA_1RA0LC_0LG---_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0RB0LE_1LA0LF_1LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0LB0RE_1RA0RF_1RE0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LF_1LA0LB_1LD1LD_---1LG_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RF_1RA0RB_1RD1RD_---1RG_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA1RF_1LA0LA_1RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA1LF_1RA0RA_1LG---_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_19 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LC0LD_1RD1LA_1RF1RG_1RA0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RC0RD_1LD1RA_1LF1LG_1LA0LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1RE---_1LA1LF_0LA0LD_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1LE---_1RA1RF_0RA0RD_1LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1871_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1RE0LA_1LA0RF_0LD0RF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1LE0RA_1RA0LF_0RD0LF_1LB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LE0LA_1LF1RE_0RD0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RE0RA_1RF1LE_0LD0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_1LA---_1LF1LE_1LA1RF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LB_1RA---_1RF1RE_1RA1LF_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1871_24 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RD_1LE0RE_1RD1LF_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LD_1RE0LE_1LD1RF_1LG1RB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
