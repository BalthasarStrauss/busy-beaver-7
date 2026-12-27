(* CTL7D_4055.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4055) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4055_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RC_1RG0LE_1LE0LF_1LA1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD0LC_1LG0RE_1RE0RF_1RA1RD_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LE_1LC0RA_0RG0LA_0LC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0RE_1RC0LA_0LG0RA_0RC0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_02 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RD_1LC1RB_---0LA_0LG0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LD_1RC1LB_---0RA_0RG0RE_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_03 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_1LB1RD_1LB0LA_0RB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_1RB1LD_1RB0RA_0LB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_04 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RB_0RE0LD_1LF0RG_1LA0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LB_0LE0RD_1RF0LG_1RA0RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_05 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LB1RE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RB1LE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_06 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_0RA0LC_1RF0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_0LA0RC_1LF0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_07 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0RF_0LA1LE_---1LC_1RB0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0LF_0RA1RE_---1RC_1LB0LG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_08 : ~halts (TM_from_str "1RB1LG_0LC0LF_1RD1LC_0RE0RB_1LA1RE_1RC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RF_1LD1RC_0LE0LB_1RA1LE_1LC1RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_09 : ~halts (TM_from_str "1RB1LG_0LC0RA_---0RD_1LE1RG_1LF1LG_1RB0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_---0LD_1RE1LG_1RF1RG_1LB0RE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4055_10 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0RB_1LA1LF_0RB1LC_0LD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0LB_1RA1RF_0LB1RC_0RD0RA_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4055_11 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_0LE---_1LA1LF_1LB1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_0RE---_1RA1RF_1RB1RE_1LF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_12 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RB_0LE0LD_1RE1LF_0LA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LB_0RE0RD_1LE1RF_0RA1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4055_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RB_1LE1RG_1LF0LA_0RE0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LB_1RE1LG_1RF0RA_0LE0RD_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_14 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD1RC_1LE0RF_1LA0LD_0RB1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD1LC_1RE0LF_1RA0RD_0LB1LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_15 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LA_1LE0RB_1LF0LD_1LB1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RA_1RE0LB_1RF0RD_1RB1LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_16 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD---_1RE0RD_0LB0LE_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD---_1LE0LD_0RB0RE_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_17 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_18 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1RF_1LE0LA_1LB1LF_0RD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1LF_1RE0RA_1RB1RF_0LD0LA_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_19 : ~halts (TM_from_str "1RB1LG_1LC---_0RF1RD_1LG1RE_1RC0LF_0RD0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LF1LD_1RG1LE_1LC0RF_0LD0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_20 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1LD_1RE0LA_0LC0RC_1RB1RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LF1RD_1LE0RA_0RC0LC_1LB1LD_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LE0LD_1LA1RD_0RG0RF_---1RE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RE0RD_1RA1LD_0LG0LF_---1LE_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_22 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RB1RF_0RD0RE_0LA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LB1LF_0LD0LE_0RA0RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_23 : ~halts (TM_from_str "1RB1LG_1LC1LC_1RE1LD_1LC0LB_---1RF_0RA1RE_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_1LE1RD_1RC0RB_---1LF_0LA1LE_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4055_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD0LC_1LE0RB_0LC0LF_0LB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD0RC_1RE0LB_0RC0RF_0RB0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
