(* CTL7D_3067.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3067) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_00 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RD0LB_1RE0RC_0LF0RG_---0LG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1LD0RB_1LE0LC_0RF0LG_---0RG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE0RB_0RE1RA_1RF1LF_1RC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE0LB_0LE1LA_1LF1RF_1LC1LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0RC_1LA0RF_0RF0RG_1LC1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0LC_1RA0LF_0LF0LG_1RC1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LE0LC_1RF0LG_0RA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LE0RD_1RE0RC_1LF0RG_0LA0LF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RE0LD_1LE0RB_1RF0LA_0RA0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LE0RD_1RE0LB_1LF0RA_0LA0LF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_05 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LE_0LE0LA_1RF0LD_0RE0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RE_0RE0RA_1LF0RD_0LE0LG_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_06 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RD_1RE0LB_1RA0RF_1RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB0LD_1LE0RB_1LA0LF_1LG---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_07 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_1RF0LE_0RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_1LF0RE_0LD1LG_0RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_08 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_1LG0LE_0LC0LF_1RD---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_1RG0RE_0RC0RF_1LD---_1LC0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_09 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_1LG0LE_0LC1LF_0LD---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_1RG0RE_0RC1RF_0RD---_1LC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LC0LC_1RF1RA_0RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_0RC0RC_1LF1LA_0LC1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_1RF0RA_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_1LF0LA_1LA---_1LE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_12 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LA0RD_0RE1RF_---1LC_0RG0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1RA0LD_0LE1LF_---1RC_0LG0RE_1LB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_13 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA0RD_0RB1RF_1LC1LB_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RA0LD_0LB1LF_1RC1RB_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_14 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LC0LD_0LE0LD_1RE0RF_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RC0RD_0RE0RD_1LE0LF_1LG0LA_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_15 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_0RE1LE_1LF0LD_1LA---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_0LE1RE_1RF0RD_1RA---_0RD0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_16 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1RC0LE_1RF0LD_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1LC0RE_1LF0RD_1LA0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_17 : ~halts (TM_from_str "1RB0LD_0LB1LC_0RD0LA_1LG0RE_1RF1LA_0RD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_0LD0RA_1RG0LE_1LF1RA_0LD1LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_18 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RE1LD_1LA0LF_1RD1RB_0LA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_0LE1RD_1RA0RF_1LD1LB_0RA0LG_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_19 : ~halts (TM_from_str "1RB0LD_0LC1RD_1RF1LA_0RE0LG_1LB1RB_0RA---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1LF1RA_0LE0RG_1RB1LB_0LA---_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3067_20 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LC1RA_1RB1LE_1RF1RG_1LB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_1RC1LA_1LB1RE_1LF1LG_1RB0LE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_21 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1RC_1RE1LF_0RB0LA_1RD1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD1LC_1LE1RF_0LB0RA_1LD1RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_22 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LC0RA_1LE0LF_0LA1LD_0LG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RC0LA_1RE0RF_0RA1RD_0RG---_1RB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1RB1RF_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1LB1LF_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3067_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LF_1LA0RB_1RB0RF_0LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1RF_1RA0LB_1LB0LF_0RG0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
