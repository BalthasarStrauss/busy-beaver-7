(* CTL7D_2975.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2975) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_00 : ~halts (TM_from_str "1RB1LC_1LC0RC_1LE0LD_0RA---_0LF0LE_1RF1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1RE0RD_0LA---_0RF0RE_1LF1RG_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2975_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG1LD_1LA0LC_---1RF_1RD0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0LG1RD_1RA0RC_---1LF_1LD0LC_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LC0LF_0RA0RF_0LD0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0RD_1RC0RF_0LA0LF_0RD0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_1RE0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_1LE0RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_04 : ~halts (TM_from_str "1RB1LC_1RC0LB_1LD0LE_1RE1LB_0RD1RF_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RB_1RD0RE_1LE1RB_0LD1LF_1LG0LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_05 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD1RF_1LE1LC_1RB0LD_---0RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD1LF_1RE1RC_1LB0RD_---0LG_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_06 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LC0RA_1RF0LG_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RC0LA_1LF0RG_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_07 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0LD_1RE0LB_1RF1RA_0RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0RD_1LE0RB_1LF1LA_0LG---_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_08 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LB0LG_1LA1RE_---0RF_1LD1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RB0RG_1RA1LE_---0LF_1RD1LF_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_09 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RE_1RB0LA_0RF0RA_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LE_1LB0RA_0LF0LA_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_10 : ~halts (TM_from_str "1RB1LD_0LC0LA_0RF0LD_1RE0LC_1RF0RG_1LA---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RA_0LF0RD_1LE0RC_1LF0LG_1RA---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_11 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1LD_1LA0LC_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1RD_1RA0RC_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_12 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RF_1RD1RE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LF_1LD1LE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RF_1LB0RE_1LD0LE_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LF_1RB0LE_1RD0RE_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD1RE_0LA0LF_1RA1RF_0LB1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_0RD1LE_0RA0RF_1LA1LF_0RB1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_15 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RF_1LA0LC_---1RD_1RG0LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0LF_1RA0RC_---1LD_1LG0RF_0LC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_16 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RE_1LE0LA_1RF0LD_0RG0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LE_1RE0RA_1LF0RD_0LG0LB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_17 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0LA_1RE1LF_1LF0RB_0LA1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0RA_1LE1RF_1RF0LB_0RA1RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_18 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LF1RD_1LE1RB_---1LF_1LG0RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RF1LD_1RE1LB_---1RF_1RG0LC_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_19 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RA0RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1LA0LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2975_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RA_1LF0RB_1RC1LG_1RG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LA_1RF0LB_1LC1RG_1LG---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_21 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2975_22 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RE0LD_0RA1LE_1LA0RF_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LE0RD_0LA1RE_1RA0LF_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_23 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LF1LG_1RF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RF1RG_1LF0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2975_24 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1RC0LG_---0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1LC0RG_---0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
