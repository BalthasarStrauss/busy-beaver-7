(* CTL7D_3775.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3775) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_00 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA1LD_0LE0RB_1LC0LF_0LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RA1RD_0RE0LB_1RC0RF_0RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RB1RE_0LF1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LB1LE_0RF1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1LA1LE_1RE0RF_0RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LC_1RA1RE_1LE0LF_0LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3775_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_0LE1LD_0RB0LE_---1RB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LF_0RE1RD_0LB0RE_---1LB_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_04 : ~halts (TM_from_str "1RB0LD_0LC---_1RE1RD_1RC1LE_1RF0LA_1RG1RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LE1LD_1LC1RE_1LF0RA_1LG1LA_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_05 : ~halts (TM_from_str "1RB0LD_0LC0RA_0RE0LD_1RA1LE_1RF0RG_0LD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LA_0LE0RD_1LA1RE_1LF0LG_0RD1RF_---1LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LB_1LA0LG_1RF---_1RG0RF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RB_1RA0RG_1LF---_1LG0LF_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_07 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RD0RB_1LE0LF_1LA1LE_1LG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1LD0LB_1RE0RF_1RA1RE_1RG1RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_08 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD1LC_1RE0LA_0RF0RG_1LD---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_1LD1RC_1LE0RA_0LF0LG_1RD---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_09 : ~halts (TM_from_str "1RB0LD_0LC1RC_0LD1LD_1RE0LA_1RG0RF_0RC0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_0RD1RD_1LE0RA_1LG0LF_0LC0LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_10 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LE1LD_1LA0LA_1RG0RF_1LA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0RE1RD_1RA0RA_1LG0LF_1RA---_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_11 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RD0RD_1RE1LA_0RF1RG_1LD1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_1LD0LD_1LE1RA_0LF1LG_1RD1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_12 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LF_0LA0LA_0RB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RF_0RA0RA_0LB1RG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_13 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LF_0LF0LA_1RB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RF_0RF0RA_1LB1RG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_14 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD0RA_1LE0LF_0LA1LC_1LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD0LA_1RE0RF_0RA1RC_1RC1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_15 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LA_1RB0LA_1RG1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RA_1LB0RA_1LG1RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_16 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_1RE1LG_1LF1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_1LE1RG_1RF1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_17 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1LB0LA_0RG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1RB0RA_0LG0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_18 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1RF_1LE0LG_0LA0LE_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1LD1LF_1RE0RG_0RA0RE_1LA0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_19 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD---_1LA0LA_0LF1RF_0RC1RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD---_1RA0RA_0RF1LF_0LC1LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_20 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD1LD_0RE1LG_1LA1RD_0LA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_0LD1RD_0LE1RG_1RA1LD_0RA1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_21 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LB_0RE1LG_1LA1RD_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RB_0LE1RG_1RA1LD_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_22 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RB_1LE0LG_1LF1LE_1RC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LB_1RE0RG_1RF1RE_1LC0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_23 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD---_1LE1LD_1LA1RE_0RA1RG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD---_1RE1RD_1RA1LE_0LA1LG_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3775_24 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RA_0LE1LF_0RA1LD_---0LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0LA_0RE1RF_0LA1RD_---0RG_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
