(* CTL7D_1227.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1227) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD1LC_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD1RC_1RA0LC_1RF0RG_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_01 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LB0RE_0LA0RF_1RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RB0LE_0RA0LF_1LG0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RB_1LE0LF_1LG0RD_1LC---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LB_1RE0RF_1RG0LD_1RC---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RA_0LA---_1RA0LF_1LG1LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LA_0RA---_1LA0RF_1RG1RD_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_1LA1LD_0LD0LG_1RF1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_1RA1RD_0RD0RG_1LF1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_05 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1LC_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1RC_1RA0LC_1RF0RG_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD1LC_1LE0RE_0RG0LF_1RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_0RD1RC_1RE0LE_0LG0RF_1LA1RF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0LF_1LA0LE_0LA0RG_0RA1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0RF_1RA0RE_0RA0LG_0LA1RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RD_1LA0RF_1LF0LF_0LA0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LD_1RA0LF_1RF0RF_0RA0LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_0RE0LA_1RF1LA_1RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RC_0LE0RA_1LF1RA_1LG0LD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD0LB_0RE0RC_1LF0RG_0LA0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD0RB_0LE0LC_1RF0LG_0RA0RD_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF1LG_1LD1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF1RG_1RD1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF1LG_1RE1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF1RG_1LE1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_1RE0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_1LE0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1227_15 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LD1LD_0RE0LA_1LB0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1RD1RD_0LE0RA_1RB0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_16 : ~halts (TM_from_str "1RB1LE_1LC1LE_1RA0LD_1LB1LG_0LF1RF_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1LA0RD_1RB1RG_0RF1LF_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_17 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LB_1LA0RC_1LF---_0RG1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD0RB_1RA0LC_1RF---_0LG1LF_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LG1LA_0RF1RA_1RE0LC_---1RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RG1RA_0LF1LA_1LE0RC_---1LA_1LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_19 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG1LA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_20 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_1LB1RA_1RD0RE_0LB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LF_1RB1LA_1LD0LE_0RB0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_21 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD1LF_1RF1LA_1LD1LG_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD1RF_1LF1RA_1RD1RG_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_22 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LG_---1RA_0RD0LF_1LA1LG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0RG_---1LA_0LD0RF_1RA1RG_1RF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1227_23 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LC_1RE0LC_1RF0RD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RC_1LE0RC_1LF0LD_0RF1LG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1227_24 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LB_1RG0RA_0LC---_0RE0LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1RB_1LG0LA_0RC---_0LE0RE_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
