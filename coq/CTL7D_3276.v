(* CTL7D_3276.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3276) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_00 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RD_1LE0LG_0LA1LF_0RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LD_1RE0RG_0RA1RF_0LA0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_01 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RD0LB_1RE0RC_1RB1LA_1LG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LD0RB_1LE0LC_1LB1RA_1RG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_02 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LB_1RE0LG_0RF1LC_1RA0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RB_1LE0RG_0LF1RC_1LA0LC_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_03 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD0LC_1RE1LF_1LF1RB_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD0RC_1LE1RF_1RF1LB_---0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RC1LA_1RF1LE_0LC1LG_---0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LC1RA_1LF1RE_0RC1RG_---0LG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3276_05 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RA_0LF0RB_1RC1LF_0LG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LA_0RF0LB_1LC1RF_0RG---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LA1LE_1LF0LA_1RB0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RA1RE_1RF0RA_1LB0RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LD1LG_---0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RD1RG_---0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_08 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0RA_1RE0RG_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0LA_1LE0LG_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3276_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LE0RA_0LC0LG_1LA---_1LG1RB_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RE0LA_0RC0RG_1RA---_1RG1LB_1LB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_10 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA0RA_1RF0LE_0LD1LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA0LA_1LF0RE_0RD1RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_11 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA1RF_0LE0LB_1RE0RC_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA1LF_0RE0RB_1LE0LC_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RE_1LE0LA_1RF0LB_---0RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LE_1RE0RA_1LF0RB_---0LG_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA1RE_1LA0LA_1LF1RF_1RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA1LE_1RA0RA_1RF1LF_1LG1LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LC1LA_1RE0LF_---0RD_1RA1LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RC1RA_1LE0RF_---0LD_1LA1RF_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RF_0LA1LE_1LB0LA_1RB0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LF_0RA1RE_1RB0RA_1LB0LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_17 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD1RE_0RE0LD_1LF0LG_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD1LE_0LE0RD_1RF0RG_1RA---_0LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RG_1LA0LB_1LA1RF_1RE0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LG_1RA0RB_1RA1LF_1LE0LB_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3276_19 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RB_1LF1LE_0LC0RB_1LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LB_1RF1RE_0RC0LB_1RE0RG_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_20 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LC1LD_1LA0LA_0RG1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RC1RD_1RA0RA_0LG1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1LE_1LG0LC_1LA0LF_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RD1RE_1RG0RC_1RA0RF_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LC1LA_1RE0LF_---0RD_1RA1LF_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RC1RA_1LE0RF_---0LD_1LA1RF_0RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_23 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LE_0RF0LE_1LF1LF_0RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RE_0LF0RE_1RF1RF_0LA0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3276_24 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_0LF0LA_0LG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_0RF0RA_0RG---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
