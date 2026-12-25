(* CTL7D_685.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 685) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1LF_1LE1RD_1RA0LC_0LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0RD1RF_1RE1LD_1LA0RC_0RA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD0LF_1LE0RA_1RC0LD_1LA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0LD0RF_1RE0LA_1LC0RD_1RA1LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LA_1LE0LE_1RF0LD_1RA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RA_1RE0RE_1LF0RD_1LA0RF_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RC_0LD1RE_1LF1LE_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LC_0RD1LE_1RF1RE_1LA0RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RD_1RE0LD_0LF0RB_1LA1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LD_1LE0RD_0RF0LB_1RA1RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LG_0LA0LE_0RD1LF_0LC---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RG_0RA0RE_0LD1RF_0RC---_1RA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RB_0RA1LD_1LF0LE_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LB_0LA1RD_1RF0RE_1LA0RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RG_0LE0LD_1RF0RC_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LG_0RE0RD_1LF0LC_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_08 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1LC_1LC0LA_1LF0LE_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD1RC_1RC0RA_1RF0RE_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1LC_1LC0RE_1LF0LE_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD1RC_1RC0LE_1RF0RE_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RC_1LE0LA_1RB0LF_0LD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD1LC_1RE0RA_1LB0RF_0RD0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_685_11 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0LC_1RA1LC_1RF1RA_1RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0RC_1LA1RC_1LF1LA_1LA1LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_685_12 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0LC_1RE1LC_1RF1RA_1RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0RC_1LE1RC_1LF1LA_1LA1LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_13 : ~halts (TM_from_str "1RB0RE_1RC1LA_1RD1LG_1LE0RF_1RG0LD_1LD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1LD1RG_1RE0LF_1LG0RD_1RD1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_14 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LC1LD_---0LE_1RF0LF_1RG1LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0RC1RD_---0RE_1LF0RF_1LG1RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_15 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD1RA_0RG0LB_0RF0RF_0RC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0RD1LA_0LG0RB_0LF0LF_0LC1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_16 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1LE_1RF1LA_0LC0LD_0RG---_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD1RE_1LF1RA_0RC0RD_0LG---_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_17 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD0RD_1LE1RB_1LF0LE_1LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1LD0LD_1RE1LB_1RF0RE_1RC0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_18 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_1LE---_1RD0LF_0RB1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1LD1LA_1RE---_1LD0RF_0LB1RG_0RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_19 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RE_---1RB_1RA0LF_1LE0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LE_---1LB_1LA0RF_1RE0RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_20 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA0RG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA0LG_1RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_21 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_1RF1LE_1LD0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB---_1LF1RE_1RD0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_22 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB0RE_0LA0LB_1LF1RE_0LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB0LE_0RA0RB_1RF1LE_0RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_23 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB0RE_0LE0LB_1LF1RE_0LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB0LE_0RE0RB_1RF1LE_0RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_685_24 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB0RF_0LE0LC_1LB---_1LG0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB0LF_0RE0RC_1RB---_1RG0LG_0RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
