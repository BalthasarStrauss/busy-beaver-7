(* CTL7D_3283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_---1RA_1LB1RF_0LA1LE_0RC1RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---1LA_1RB1LF_0RA1RE_0LC1LG_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG1LA_0LE0RG_0RB0LF_0RD---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG1RA_0RE0LG_0LB0RF_0LD---_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD1LC_1RA0LE_1LC1LD_0RG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LD1RC_1LA0RE_1RC1RD_0LG---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RE0LD_0RE0LC_1RA1RG_1LG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LE0RD_0LE0RC_1LA1LG_1RG1LB_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_04 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LE1RA_0LE0RC_0LA1LF_1LB1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1RE1LA_0RE0LC_0RA1RF_1RB1RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD1LC_1RE0LG_0RA0LF_0LC1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD1RC_1LE0RG_0LA0RF_0RC1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_06 : ~halts (TM_from_str "1RB1RD_1RC---_1LC1RA_0RE1LG_0RF1LG_1LC1RF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RC1LA_0LE1RG_0LF1RG_1RC1LF_1LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD---_1RE0LB_1LB1RA_1LG1LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0LD---_1LE0RB_1RB1LA_1RG1RD_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1LG_---0RE_1LF1RG_0LC0LF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA1RG_---0LE_1RF1LG_0RC0RF_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RB_1LE1LD_0LF0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LB_1RE1RD_0RF0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_10 : ~halts (TM_from_str "1RB1RD_1RC1RA_1RD0RB_1LE1RE_1RF0LA_1LG---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1LD0LB_1RE1LE_1LF0RA_1RG---_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_11 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LG0RD_1LE1RA_1LF1RB_1LC0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1RG0LD_1RE1LA_1RF1LB_1RC0RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LC0LG_1RA0LF_1LB1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE1RD_1RC0RG_1LA0RF_1RB1RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_13 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD0LD_1RA1LC_0RG1RF_0RA1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1RD0RD_1LA1RC_0LG1LF_0LA1RA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3283_14 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0LF_1RE1RA_1LC1RG_1RE1LD_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0LD0RF_1LE1LA_1RC1LG_1LE1RD_0RG0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_15 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RA_1LG1LE_1RF0LB_---0RD_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1LA_1RG1RE_1LF0RB_---0LD_0LC1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3283_16 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LB1LD_1RA0LA_1LF0RB_---1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RB1RD_1LA0RA_1RF0LB_---1RC_1LB0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3283_17 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LB_1LF0RG_0LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RB_1RF0LG_0RA0RF_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_18 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LB_1LF1RG_0LA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RB_1RF1LG_0RA0RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_19 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LB_1LF1RG_0LA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RB_1RF1LG_0RA0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_20 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1LE1LF_0RF1RF_1LC1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD0RC_1RE1RF_0LF1LF_1RC1LG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_21 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD1LB_1RA0LA_1RF0RA_1LF1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD1RB_1LA0RA_1LF0LA_1RF1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_22 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RA0LD_1LC0LG_0LE1RF_0RC---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LA0RD_1RC0RG_0RE1LF_0LC---_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_23 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RG1RD_0RG1RE_1LB1RC_0LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LG1LD_0LG1LE_1RB1LC_0RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3283_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE1LD_1RE1LC_1RG0LF_---0LD_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE1RD_1LE1RC_1LG0RF_---0RD_1LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
