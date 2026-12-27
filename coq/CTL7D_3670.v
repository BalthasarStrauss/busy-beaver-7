(* CTL7D_3670.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3670) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_00 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_01 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_1RF1LA_1LG0LA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_1LF1RA_1RG0RA_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_02 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RF1LD_0LE0RC_1LB1LE_1RD1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1LF1RD_0RE0LC_1RB1RE_1LD1LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_03 : ~halts (TM_from_str "1RB0RG_0LC1LE_---0LD_1LA1LB_1RE0LF_1RA1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_---0RD_1RA1RB_1LE0RF_1LA1RG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LE1LD_1LC0LC_0RF0RD_1LB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RE1RD_1RC0RC_0LF0LD_1RB1LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_05 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LC_1LE1RA_0LF1LE_0RA0LE_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RC_1RE1LA_0RF1RE_0LA0RE_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_06 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LC_1LE1RA_0LF1LE_0RB0LE_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RC_1RE1LA_0RF1RE_0LB0RE_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_07 : ~halts (TM_from_str "1RB0RG_0RC0LA_1LD1RB_0LE0RE_1RA0LF_1LC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1RD1LB_0RE0LE_1LA0RF_1RC0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3670_08 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RA_1LF0LB_1LC1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LA_1RF0RB_1RC1RB_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_09 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD1LC_1LE0LE_0LF0LD_0RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD1RC_1RE0RE_0RF0RD_0LA1LA_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_10 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_11 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_12 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LC0RD_1RA0LE_0LD1LF_1RE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RC0LD_1LA0RE_0RD1RF_1LE0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_13 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_14 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LA_1LE---_1RD1LF_1LG0LE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RA_1RE---_1LD1RF_1RG0RE_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_15 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD1LC_0LE1RE_1RA0RF_1LD0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD1RC_0RE1LE_1LA0LF_1RD0RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_16 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1LC_1LG0LE_1RF0LD_1LE0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LD1RC_1RG0RE_1LF0RD_1RE0LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3670_17 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RG0RE_1RF---_0RG0RC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD0RB_1LG0LE_1LF---_0LG0LC_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_18 : ~halts (TM_from_str "1RB0RG_1LC0LD_---0LD_1RE0LE_1RF1LB_0LA1LA_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---0RD_1LE0RE_1LF1RB_0RA1RA_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_19 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LE1LD_1LB---_1LF0RB_1RA1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RE1RD_1RB---_1RF0LB_1LA1RG_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RE_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_21 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LD1LB_1LE1LC_1LF0LG_1RA---_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0RD1RB_1RE1RC_1RF0RG_1LA---_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_22 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1LA_0LA1LE_0RF1LC_1LD1RE_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---1RA_0RA1RE_0LF1RC_1RD1LE_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_23 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_1RF0RF_0RD1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_1LF0LF_0LD1LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3670_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_1RA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_1LA0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
