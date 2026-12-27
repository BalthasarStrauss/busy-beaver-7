(* CTL7D_3172.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3172) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1LE0LE_1LA1LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_1RE0RE_1RA1RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LC_1RE0LF_0RD1LA_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RC_1LE0RF_0LD1RA_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3172_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE0LD_0RD1LC_1LF1LA_0RG1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE0RD_0LD1RC_1RF1RA_0LG1RD_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_03 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LD0LC_1RE1LC_1LG0RF_1RA1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RD0RC_1LE1RC_1RG0LF_1LA1LE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LE0LD_1LC0RF_0RA0LE_1RG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RE0RD_1RC0LF_0LA0RE_1LG0LB_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD0LC_1RE1LG_0RF---_1RA1RE_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD0RC_1LE1RG_0LF---_1LA1LE_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_06 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1LA0LB_0RG---_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1RA0RB_0LG---_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_07 : ~halts (TM_from_str "1RB1RA_1RC0RE_0LD0LC_---1RE_0LF0LG_0RA1LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0RD0RC_---1LE_0RF0RG_0LA1RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_08 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LD_0LF0LE_---1LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RD_0RF0RE_---1RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_09 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LD0RG_1RF1LB_1LC0RF_0LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_1RD0LG_1LF1RB_1RC0LF_0RB0RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3172_10 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1LE_0LE1LC_1LF0LC_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1RE_0RE1RC_1RF0RC_1LG0LA_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_11 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1LB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1RB1RG_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3172_12 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LF_1LE1RB_1LC1LD_0LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LF_1LD0RF_1RE1LB_1RC1RD_0RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_13 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RG_1LE0LE_1RB0LD_0LF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LG_1RE0RE_1LB0RD_0RF0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_14 : ~halts (TM_from_str "1RB1RB_1LC0LF_1LD1LC_1RE0LB_---1RF_0RG0LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_1RD1RC_1LE0RB_---1LF_0LG0RE_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_15 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA1LD_0LE0LC_0LF1LG_0LC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1LA1RD_0RE0RC_0RF1RG_0RC0LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_16 : ~halts (TM_from_str "1RB1RB_1LC1LG_1LD0LB_1RE0RF_0RA1RD_1RD---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RG_1RD0RB_1LE0LF_0LA1LD_1LD---_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_17 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_0RE0LA_1LF1LE_1RA1LG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_0LE0RA_1RF1RE_1LA1RG_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3172_18 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0RB_0LA1LE_1LG1LF_1LD0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0LB_0RA1RE_1RG1RF_1RD0RD_---1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_19 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LF_0RA1LE_0LC1RF_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RF_0LA1RE_0RC1LF_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_20 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD1RC_1RG1LE_0LF1LB_1LD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD1LC_1LG1RE_0RF1RB_1RD0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_21 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD---_0RE0RF_1RF1RA_1LB0LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD---_0LE0LF_1LF1LA_1RB0RG_0RE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3172_22 : ~halts (TM_from_str "1RB1RC_0LA1RD_1RD1RG_1LE1RA_1LB1LF_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LD_1LD1LG_1RE1LA_1RB1RF_1LG0RE_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1RG0LE_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1LG0RE_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3172_24 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE0LG_1RB1LF_1RC0LE_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE0RG_1LB1RF_1LC0RE_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
