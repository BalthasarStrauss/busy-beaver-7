(* CTL7D_3437.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3437) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_1LA1LE_0RE0LF_0LC1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LA0RD_1RA1RE_0LE0RF_0RC1LD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1RE1LC_0RA1RF_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1LE1RC_0LA1LF_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_1LE0LC_1RF0LC_1LA0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_1RE0RC_1LF0RC_1RA0LF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_03 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1LG1RE_0LC0LF_0RC1LA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1RG1LE_0RC0RF_0LC1RA_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_04 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RC_0LE0RB_0RF1LF_0RC0LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LC_0RE0LB_0LF1RF_0LC0RA_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_05 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RF_1LE1RF_1LG0LD_0RA0RE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LF_1RE1LF_1RG0RD_0LA0LE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_06 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD1RD_1LE1RA_1LB---_1LG0LB_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0LD1LD_1RE1LA_1RB---_1RG0RB_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RC_1LE1LD_0RF0LC_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LC_1RE1RD_0LF0RC_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RA_1LE0RC_1LA0LD_1LB0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD0LA_1RE0LC_1RA0RD_1RB0LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_09 : ~halts (TM_from_str "1RB0LG_1RC1LC_0LD0RD_0RB1LE_0LF0LE_1RD0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_0RD0LD_0LB1RE_0RF0RE_1LD0RA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RF_0LA1LE_1RA1LD_1RC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD0LF_0RA1RE_1LA1RD_1LC1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_11 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LB0LE_---1LF_0LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RB0RE_---1RF_0RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_12 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LB1LE_---0LF_0LD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RB1RE_---0RF_0RD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_13 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0LF_1RE---_1RF0LB_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RB0RF_1LE---_1LF0RB_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_14 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_0LF0RE_1LF1RB_1LA0RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD---_0RF0LE_1RF1LB_1RA0LA_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_15 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RE_0LF0LE_1RA0RC_1LA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LE_0RF0RE_1LA0LC_1RA0RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_16 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD0RF_0LE0RE_1RB1LF_1LD1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD0LF_0RE0LE_1LB1RF_1RD1LA_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA0LF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA0RF_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_18 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1RA1LE_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1LA1RE_1RG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3437_19 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RF1RD_0LB---_1LB0RG_1RA0RB_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_1LF1LD_0RB---_1RB0LG_1LA0LB_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC0LD_1RE1LD_1RB1RF_0RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC0RD_1LE1RD_1LB1LF_0LA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3437_21 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA1LD_0LE1LG_1LB0RD_1RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RA1RD_0RE1RG_1RB0LD_1LA0RG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_22 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LE1LD_0RE0LA_---1LF_0LG0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_0RE1RD_0LE0RA_---1RF_0RG0LA_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_23 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LA_1LE1RC_0LF0LE_1LG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1LD0RA_1RE1LC_0RF0RE_1RG1RD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3437_24 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RF0LD_1LE---_0RB0LG_0RA0RC_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LF0RD_1RE---_0LB0RG_0LA0LC_0RF1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
