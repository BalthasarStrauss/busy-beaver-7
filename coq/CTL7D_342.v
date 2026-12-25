(* CTL7D_342.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 342) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_00 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LD0LB_0LE1LD_1RF1LF_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1RD0RB_0RE1RD_1LF1RF_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_01 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LE1RD_1RC0RD_1LD1LA_---1LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1RE1LD_1LC0LD_1RD1RA_---1RG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_02 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD0LB_0LE1LD_1RF1LF_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD0RB_0RE1RD_1LF1RF_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_03 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RF1LD_0RA0RA_1LB1LG_1RA0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LF1RD_0LA0LA_1RB1RG_1LA0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_04 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RF1LD_0RA1RG_1LB1LG_1RA0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LF1RD_0LA1LG_1RB1RG_1LA0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_05 : ~halts (TM_from_str "1RB0LE_1LC0LG_---1LD_1RE0RF_0LA1RA_1LG1RD_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_---1RD_1LE0LF_0RA1LA_1RG1LD_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_06 : ~halts (TM_from_str "1RB0LE_1LC0LG_0LD0LB_1RE0LB_0RF---_0RA0RC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_0RD0RB_1LE0RB_0LF---_0LA0LC_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_07 : ~halts (TM_from_str "1RB0LE_1LC0LG_0LF1LD_1LE1LC_1RC0RB_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_0RF1RD_1RE1RC_1LC0LB_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_08 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RA0LD_1LB0RE_1RD1RF_0RD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LA0RD_1RB0LE_1LD1LF_0LD0RD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_09 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RD1LC_1RF1RA_0RF0LA_1RG---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LD1RC_1LF1LA_0LF0RA_1LG---_1RA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1LD_1RE---_1LA0RF_0LG0RC_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RD1RD_1LE---_1RA0LF_0RG0LC_1LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1LD_1RE0LG_1LA0RF_1RC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RD1RD_1LE0RG_1RA0LF_1LC1LE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LE1LD_1LE1LF_1RA0RC_1LG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RE1RD_1RE1RF_1LA0LC_1RG0RC_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_13 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LD_0LE1LC_1RF0LG_0RB1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RD_0RE1RC_1LF0RG_0LB1LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0LD_0LB0LG_1LA1RF_0RE0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA0RD_0RB0RG_1RA1LF_0LE0LF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_15 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA1LD_0LE0LG_1LA0LF_1RB---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA1RD_0RE0RG_1RA0RF_1LB---_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA1LD_0LE0LG_1LA1LF_1LD---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA1RD_0RE0RG_1RA1RF_1RD---_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_1RE1LF_1RC1LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_1LE1RF_1LC1RE_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1LC_---0RA_1RF1LE_1RG1LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1RC_---0LA_1LF1RE_1LG1RA_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_1RG---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_1LG---_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RG_0RF0LA_1LE0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LG_0LF0RA_1RE0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_21 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA1RF_1LA0LA_0RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA1LF_1RA0RA_0LG---_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_22 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA1RF_1LA0LA_1RG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA1LF_1RA0RA_1LG---_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_342_23 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_0LE0LG_1LA0LF_1RB---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LF1RD_0RE0RG_1RA0RF_1LB---_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_342_24 : ~halts (TM_from_str "1RB0LE_1LC0RB_0RC1LD_1RD1LE_0LA0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0LC1RD_1LD1RE_0RA0RF_1LA1RG_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
