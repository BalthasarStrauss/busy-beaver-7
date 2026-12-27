(* CTL7D_3051.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3051) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LD1LC_1RE0LG_1RF1LE_1RB0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RD1RC_1LE0RG_1LF1RE_1LB0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RA_0LF1LA_1RG0RC_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LA_0RF1RA_1LG0LC_1LC0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1LD_0LE1LG_1LA1LE_0RB1RB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_---1RD_0RE1RG_1RA1RE_0LB1LB_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1LD_0LE1LG_1LA1LE_0RB1RB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_---1RD_0RE1RG_1RA1RE_0LB1LB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RD1RC_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LD1LC_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_05 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA1RE_1LB1LD_1RF0RC_1RG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA1LE_1RB1RD_1LF0LC_1LG1RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LD---_1RF0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RD---_1LF0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RF_0RE1LE_0LF1LA_1LG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0LF_0LE1RE_0RF1RA_1RG0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_0LC1RE_1RF0RB_0RG0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_0RC1LE_1LF0LB_0LG0LC_1RC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RC0LC_1RF0RC_1RB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LC0RC_1LF0LC_1LB0LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LF_1LB1LE_0RB1LA_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RF_1RB1RE_0LB1RA_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RA_1LE1LB_1RF0LD_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LA_1RE1RB_1LF0RD_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RF_0LE0LF_1LF0LG_1RA0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LF_0RE0RF_1RF0RG_1LA0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RB0LE_1RA0LD_1RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LB0RE_1LA0RD_1LG1LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LG0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3051_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RF_0LE1LE_1LF1LD_1LA0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LF_0RE1RE_1RF1RD_1RA0LA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_16 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_0LA1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_0RA1LF_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LB_1LC0LA_0RA1RF_1RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RB_1RC0RA_0LA1LF_1LG1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RE_0LA0LB_0LA1RF_1RG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LE_0RA0RB_0RA1LF_1LG0RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA---_1RF0LE_1RA0LD_1RG0RE_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA---_1LF0RE_1LA0RD_1LG0LE_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_20 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD0LG_0RE0LE_1LF0LC_1LA0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD0RG_0LE0RE_1RF0RC_1RA0LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_21 : ~halts (TM_from_str "1RB1LE_0LB1LC_0RD1RF_1RG0RE_1LA0LG_---1RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1RC_0LD1LF_1LG0LE_1RA0RG_---1LC_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_22 : ~halts (TM_from_str "1RB1LE_0LC---_0LG1RD_1LA1RF_1LF0RF_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0RG1LD_1RA1LF_1RF0LF_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_23 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RF1RD_1LA0RC_1LB0LD_1RD---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_0LF1LD_1RA0LC_1RB0RD_1LD---_0RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3051_24 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1RD_1LA1RD_0LF1LG_1LA0LF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1LD_1RA1LD_0RF1RG_1RA0RF_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
