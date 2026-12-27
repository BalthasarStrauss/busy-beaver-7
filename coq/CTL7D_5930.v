(* CTL7D_5930.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5930) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE1RG_0RB0LF_1LA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE1LG_0LB0RF_1RA1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_01 : ~halts (TM_from_str "1RB0LC_0RC0RC_0RD0RB_1RE---_1LF1LE_0RE1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LC_0LD0LB_1LE---_1RF1RE_0LE1RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_02 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD0RG_1LE---_1LF0LE_0LA0LA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD0LG_1RE---_1RF0RE_0RA0RA_1LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RB_0LD1RA_0LF---_0LG0RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LB_0RD1LA_0RF---_0RG0LG_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5930_04 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE1RG_0LB1RF_0RD---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RA_0LE1LG_0RB1LF_0LD---_1RG0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RA0LG_0LE1RA_---1LF_0RD0RE_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LA0RG_0RE1LA_---1RF_0LD0LE_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_1RE---_1RB1RC_1LE0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RF_1LE---_1LB1LC_1RE0RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_1LE0RD_1RB0RD_---1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RF_1RE0LD_1LB0LD_---1RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_1RF0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA0RF_1LF0LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LF1LD_1LE1LA_0LB0RG_1RD---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RF1RD_1RE1RA_0RB0LG_1LD---_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RE_1LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LE_1RA0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_11 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_12 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_0RE1RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5930_13 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1LF_1RE---_1RF0RG_0LG0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1RF_1LE---_1LF0LG_0RG0LB_0RC1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD0RA_1LD0LE_0RA1LF_0RF0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1LD0LA_1RD0RE_0LA1RF_0LF0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA0LD_0RE1LA_1RD1RA_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA0RD_0LE1RA_1LD1LA_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_16 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RG1LA_0RA1LE_0LF1LC_0LG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LG1RA_0LA1RE_0RF1RC_0RG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RG_1LE1LD_1RB0LF_0RB1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LG_1RE1RD_1LB0RF_0LB1RC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_18 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RF_1LB0LE_1LA1RG_1RC1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LF_1RB0RE_1RA1LG_1LC1LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_19 : ~halts (TM_from_str "1RB0LD_0RC1RD_0RD1LF_1LE1RA_0LA1LG_1LC0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_0LD1RF_1RE1LA_0RA1RG_1RC0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_20 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LE1LD_1RB1LF_0LC0LF_1RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1RE1RD_1LB1RF_0RC0RF_1LG0LA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_21 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RA_1LE0RF_0LF0RB_1RG0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LA_1RE0LF_0RF0LB_1LG0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_22 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RB0LC_---0RE_1LF1RE_0LG0LA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0LB0RC_---0LE_1RF1LE_0RG0RA_1LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_23 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LE_0RE0RD_1LF1LG_0LF1RB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1RE_0LE0LD_1RF1RG_0RF1LB_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5930_24 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RG_0LA0LC_0LB0RF_0RG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LG_0RA0RC_0RB0LF_0LG---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
