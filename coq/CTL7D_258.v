(* CTL7D_258.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 258) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_0RE0RG_1RE1RA_1LC---_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_0LE0LG_1LE1LA_1RC---_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_0RE0RG_1RE1RA_1LC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_0LE0LG_1LE1LA_1RC---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_0RE1LC_1RE1RA_0LG---_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_0LE1RC_1LE1LA_0RG---_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LA_1RE1LD_1RG1RA_1LC1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RA_1LE1RD_1LG1LA_1RC1LE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LC_0LE0LA_1RE0LF_---0RA_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD1RC_0RE0RA_1LE0RF_---0LA_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LA_1RE0LB_0RC1RF_1RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RA_1LE0RB_0LC1LF_1LA1LB_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LA_1RE1LF_0RC1RF_1RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RA_1LE1RF_0LC1LF_1LA1LB_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_258_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LC_0RE1RF_1LD1RF_1RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RC_0LE1LF_1RD1LF_1LB0RF_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_258_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LC_0RE1RF_1LG1RF_1RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RC_0LE1LF_1RG1LF_1LB0RF_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RE0RD_1RF1RC_0LC1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0RA_0LE0LD_1LF1LC_0RC1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RE0RG_1RE1RF_1RB---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0RA_0LE0LG_1LE1LF_1LB---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LE_1RD1RB_---1LF_0LC1LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RE_1LD1LB_---1RF_0RC1RC_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_12 : ~halts (TM_from_str "1RB0LC_1LA1LB_0LD0LA_1RD0RE_1RB0RF_---0LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RB_0RD0RA_1LD0LE_1LB0LF_---0RG_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_13 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LA0LD_0RE1LA_1RF0RG_1RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RC_1RA0RD_0LE1RA_1LF0LG_1LA1LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1RB_1LA0RE_1RG1RF_0RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1LB_1RA0LE_1LG1LF_0LA1LD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_15 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1LA1LD_1RG0RF_1RB1RE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD---_1RA1RD_1LG0LF_1LB1LE_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_16 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1LA1LD_1RG0RF_1RB1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD---_1RA1RD_1LG0LF_1LB1LE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_17 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LB_0RE---_1LA1RF_1RD0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RB_0LE---_1RA1LF_1LD0LG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_18 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LB_0RE---_1LA1RF_1RD0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RB_0LE---_1RA1LF_1LD0LG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_19 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD1LA_1RE0LB_1RG0LA_---1LD_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD1RA_1LE0RB_1LG0RA_---1RD_0RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_20 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LA1LD_0RE0RF_1LG1RD_0RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RA1RD_0LE0LF_1RG1LD_0LC1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_21 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_1LE1LA_1RF0LD_1RG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RD1RC_1RE1RA_1LF0RD_1LG0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_22 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD0LE_1RA---_1LF0LG_1LB0LF_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_0LD0RE_1LA---_1RF0RG_1RB0RF_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_23 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD0LG_0RE1RF_1LA0LE_1RE1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1RD0RG_0LE1LF_1RA0RE_1LE1LD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_258_24 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RA1LD_1RF0LE_1LA0LD_0RG---_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LA1RD_1LF0RE_1RA0RD_0LG---_1LG1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
