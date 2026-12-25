(* CTL7D_334.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 334) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RE_0LB0LA_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LA_0RA1LE_0RB0RA_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA1RF_1LA0LA_1RG1RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RA1LF_1RA0RA_1LG1LA_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_334_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LC_1LA1RC_1LD0RD_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RC_1RA1LC_1RD0LD_1LG0LA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RE_1LA1LE_0LD0RG_1RA---_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LE_1RA1RE_0RD0LG_1LA---_1LC0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LF_1LA0LF_1LB0RG_1RB0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RF_1RA0RF_1RB0LG_1LB0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LF_1LA0LF_1LB1RD_1RB0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RF_1RA0RF_1RB1LD_1LB0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RA_1LE---_0LF1LE_1RA0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LA_1RE---_0RF1RE_1LA0RG_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RB_1LA---_1RF0LA_1LG0LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LB_1RA---_1LF0RA_1RG0RF_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1RE0LA_1LF---_1LF0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1LE0RA_1RF---_1RF0RG_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RE_0LA0RD_0RF0LA_1LD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LE_0RA0LD_0LF0RA_1RD0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD1RF_1LD1RE_1LC0LA_---1RA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD1LF_1RD1LE_1RC0RA_---1LA_1RA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA---_0LF0LA_0RA0LD_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA---_0RF0RA_0LA0RD_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA---_0LF0LE_0RA0LD_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA---_0RF0RE_0LA0RD_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA---_0LF0LE_0RA0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA---_0RF0RE_0LA0RD_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_334_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RB_1LE---_1LF0LB_1LA0LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LB_1RE---_1RF0RB_1RA0RC_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_334_15 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RB_1LE---_1LF1LD_1LA0LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LB_1RE---_1RF1RD_1RA0RC_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_16 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RE_1LA---_0LF0LA_0RA0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LE_1RA---_0RF0RA_0LA0RD_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_17 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RE_1LA---_0LF0LE_0RA0LD_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LE_1RA---_0RF0RE_0LA0RD_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_18 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA1LG_1LF---_1LA1RB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RA1RG_1RF---_1RA1LB_1RC0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_19 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LE_0LE1LD_1RF0LC_0RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RE_0RE1RD_1LF0RC_0LA1LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_20 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_0LE---_1LF0LE_0LA1LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_0RE---_1RF0RE_0RA1RG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_21 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LC_1RE0RA_0LF1LD_1LC1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RC_1LE0LA_0RF1RD_1RC1RE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA---_1RF0LA_1LE0LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA---_1LF0RA_1RE0RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_23 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0LD_1LE1LA_1LF1LC_1RG0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0RD_1RE1RA_1RF1RC_1LG0LB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_334_24 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RA_0LB1RF_0LA1RD_1RG---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LA_0RB1LF_0RA1LD_1LG---_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
