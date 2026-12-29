(* CTL7D_6585.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6585) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_0LE0LE_1LF1LG_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_0RE0RE_1RF1RG_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LC1LD_1LF1RE_0RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1RD_0RC1RD_1RF1LE_0LA0LB_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_03 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1LE1RD_1LB0LE_1LA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_1RE1LD_1RB0RE_1RA0LE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6585_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RA1LC_0RE1RD_1RF1RG_0RB---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LE1LD_1LF1LG_0LB---_1LB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_05 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RE1RD_0RF0LA_0LA1RC_1LB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_0LE1LD_0LF0RA_0RA1LC_1RB0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_06 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LG_1RE1LD_0LC0RF_---0RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RG_1LE1RD_0RC0LF_---0LC_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6585_07 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RF1RD_1RA1LE_0LC1LB_---0RG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_1LF1LD_1LA1RE_0RC1RB_---0LG_0RD0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6585_08 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RF_1RE0LA_0LA0LD_1RG0RB_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LF_1LE0RA_0RA0RD_1LG0LB_1RC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LD0RG_1RF0LE_1LA1LE_1RC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RD0LG_1LF0RE_1RA1RE_1LC1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_10 : ~halts (TM_from_str "1RB1LD_1RC1RA_1RD---_1LA0RE_1LE0LF_1RG1LF_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1LD---_1RA0LE_1RE0RF_1LG1RF_0LD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6585_11 : ~halts (TM_from_str "1RB1LE_1LC0LA_1LG0RD_---0RE_1LF0RB_0LB0LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_1RG0LD_---0LE_1RF0LB_0RB0RC_1LD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LG_0RG0LE_---1LF_1LB0LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RG_0LG0RE_---1RF_1RB0RC_1LA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_13 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RB1RD_0RE0LA_1LF0RG_1LC0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0LB1LD_0LE0RA_1RF0LG_1RC0RF_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LE_1LC0RG_1RF1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RE_1RC0LG_1LF1LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_15 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LE_1LB0RF_1RB0LA_---0LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RE_1RB0LF_1LB0RA_---0RA_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_16 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LE_1LE0RF_---1LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RE_1RE0LF_---1RG_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_17 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LF_1LF---_1LF0RA_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RF_1RF---_1RF0LA_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_18 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD---_1LE1RD_0RF0LD_0LE0RA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1LD---_1RE1LD_0LF0RD_0RE0LA_1LF0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_0LE0LE_1LB0LC_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_0RE0RE_1RB0RC_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6585_20 : ~halts (TM_from_str "1RB1RA_1RC1LE_0LD0RA_1LF0LE_0LD1LD_0RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_0RD0LA_1RF0RE_0RD1RD_0LC0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_21 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1RE0RD_1RF1RA_1LB1RD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1LE0LD_1LF1LA_1RB1LD_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1LG_0RF1LE_0RA1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1RG_0LF1RE_0LA1RD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6585_23 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0LF1LE_0RG1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0RF1RE_0LG1RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6585_24 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0RA0LF_1LE1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0LA0RF_1RE1RF_1RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
