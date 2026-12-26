(* CTL7D_1792.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1792) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_00 : ~halts (TM_from_str "1RB1RF_0RC1LG_1LD1RB_1RE0LB_0LA1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1RD1LB_1LE0RB_0RA1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_01 : ~halts (TM_from_str "1RB1RF_0RC1LG_1LD1RB_1RE0LB_1RB1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1RD1LB_1LE0RB_1LB1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1792_02 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD---_1LE0LG_1RA0LD_0RA0RD_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD---_1RE0RG_1LA0RD_0LA0LD_1LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_03 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD0LE_1RE0LF_1LC1LB_1LG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD0RE_1LE0RF_1RC1RB_1RG1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_04 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD0RA_0RE0LB_1RF---_1RG0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD0LA_0LE0RB_1LF---_1LG0LG_1RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_05 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LD_1LE0LA_1RF0RC_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD0RD_1RE0RA_1LF0LC_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_06 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LG_0RD0LE_1LF---_0RA0LC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD0RG_0LD0RE_1RF---_0LA0RC_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_07 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_08 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD---_1LE1RG_0LA0LE_1LE1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD---_1RE1LG_0RA0RE_1RE1RG_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_09 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD1RF_1RE0RA_0LA0LE_1LE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD1LF_1LE0LA_0RA0RE_1RE0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_10 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD0RA_1LE---_0LA1LC_1LF1LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD0LA_1RE---_0RA1RC_1RF1RG_1LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1792_11 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD0RD_1LE0RG_1LE1LA_0RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD0LD_1RE0LG_1RE1RA_0LA0RF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_12 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1LG_1RE---_1LF1LE_1LG0RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1RG_1LE---_1RF1RE_1RG0LA_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_13 : ~halts (TM_from_str "1RB1RF_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1LC0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1RC0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_14 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LC1RD_1RA0LE_1LB0LD_1RG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1RC1LD_1LA0RE_1RB0RD_1LG---_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_15 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0LF_0LE1RG_1LA1LE_0LE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0RF_0RE1LG_1RA1RE_0RE1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1792_16 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD1LA_1RE1RA_0LA0RG_1LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD1RA_1LE1LA_0RA0LG_1RC0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1792_17 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD1LA_1RE1RA_1LC0RG_1LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD1RA_1LE1LA_1RC0LG_1RC0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_18 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD0LE_0LE0LG_1RA0RE_0LD---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD0RE_0RE0RG_1LA0LE_0RD---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_19 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD1LF_1RB0LE_1RA0LD_0RE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD1RF_1LB0RE_1LA0RD_0LE0LG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_20 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD1LF_1RB0LE_1RA0LD_0RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD1RF_1LB0RE_1LA0RD_0LE0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_21 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD1LF_1RB0LE_1RD0LD_0RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD1RF_1LB0RE_1LD0RD_0LB0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LE_1LE0RE_0LF0LC_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA0RE_1RE0LE_0RF0RC_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_23 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0LF_1LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0RF_1RD---_1RG0LF_0RG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1792_24 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_---0RE_0LB1RA_1RC0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RC1RA_---0LE_0RB1LA_1LC0RG_0LF1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
