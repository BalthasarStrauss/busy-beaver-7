(* CTL7D_5917.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5917) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_00 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RE0RF_0RF---_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LE0LF_0LF---_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_01 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LB1RA_0RB---_0RF1RD_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RB1LA_0LB---_0LF1LD_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_0RB1RE_0RF---_1LG0RD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_0LB1LE_0LF---_1RG0LD_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_03 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LC1RA_0RE0RF_1LA---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_0RC1LA_0LE0LF_1RA---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_04 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RA0LB_1LE1RA_1LC0LF_1LB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_0LA0RB_1RE1LA_1RC0RF_1RB1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LD0LC_0RE1LG_0LF0RB_1RA---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RD0RC_0LE1RG_0RF0LB_1LA---_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_06 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD---_1LF1RE_1RD0RE_1LG1LD_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0RD---_1RF1LE_1LD0LE_1RG1RD_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0RC_1LF0RE_0LG1LB_0LD1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0LC_1RF0LE_0RG1RB_0RD1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_08 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0RB_---1LE_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0LB_---1RE_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_09 : ~halts (TM_from_str "1RB0RD_1RC1LG_0RD1RF_1LE0LA_0LF---_0RB0RF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_0LD1LF_1RE0RA_0RF---_0LB0LF_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_10 : ~halts (TM_from_str "1RB0RE_0LC0LD_---1RD_1LE1RA_1RC0LF_1LG0LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_---1LD_1RE1LA_1LC0RF_1RG0RG_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_11 : ~halts (TM_from_str "1RB0RE_0LC1RA_---1LD_0RB0LE_1LD1LF_0LG1LD_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_---1RD_0LB0RE_1RD1RF_0RG1RD_0LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_12 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LA_1RC1LG_1RF0RF_0LD1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1RA_1LC1RG_1LF0LF_0RD1LE_0RA0RG") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5917_13 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD1RE_1LC0RG_1LF0RE_0LF1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD1LE_1RC0LG_1RF0LE_0RF1LA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_14 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_15 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RC_0LA1LG_0LF1LD_0RB---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD1LC_0RA1RG_0RF1RD_0LB---_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_16 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RC_0LA1LG_0RB---_0LE1LD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LC_0RA1RG_0LB---_0RE1RD_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5917_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA1LD_1LB0LB_0LC0RF_---1RC_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LA1RD_1RB0RB_0RC0LF_---1LC_0LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_18 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LD1RA_1LC0RF_0RB0RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RD1LA_1RC0LF_0LB0LG_0LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_19 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RC_0LB0RA_1LF0RB_1LG---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LC_0RB0LA_1RF0LB_1RG---_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_20 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LD1LE_1RF1LE_---1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RD1RE_1LF1RE_---1LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_21 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RB_0LD0RA_1LC1LF_1LF1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LB_0RD0LA_1RC1RF_1RF1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_22 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD---_1RG1LE_0RA1LF_0LG0LF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD---_1LG1RE_0LA1RF_0RG0RF_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_23 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1LC_0RA1LA_0RB0LF_1LE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1RC_0LA1RA_0LB0RF_1RE1RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5917_24 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1RB_1LE1LA_0LF0LD_1LB0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD1LB_1RE1RA_0RF0RD_1RB0LA_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
