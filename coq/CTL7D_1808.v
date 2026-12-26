(* CTL7D_1808.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1808) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_00 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LB---_1LF1LG_0RA1LA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RB---_1RF1RG_0LA1RA_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_01 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RB_1RE1LC_1LB1LA_0LA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LB_1LE1RC_1RB1RA_0RA1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1808_02 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD---_1LE0RD_0LF1RA_1LA0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD---_1RE0LD_0RF1LA_1RA0LG_0RG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RF_1LE0LE_1RA1LE_0RG0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LF_1RE0RE_1LA1RE_0LG0LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LF0RG_---0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RF0LG_---0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LC0RG_---1LE_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RC0LG_---1RE_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LE0RF_1RB1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RE0LF_1LB1LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LE1RF_0LG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RE1LF_0RG0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_08 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0RG_1LE1LA_0LA1LF_1LD---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0LG_1RE1RA_0RA1RF_1RD---_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_09 : ~halts (TM_from_str "1RB0LD_1LC---_1RD1LC_0RE0RC_1LF1RB_1LG0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LD1RC_0LE0LC_1RF1LB_1RG0RG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD0LC_1LA1LF_1RA1RE_1LG1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0LD0RC_1RA1RF_1LA1LE_1RG1RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_1LA0LF_1RB0RE_1LG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD0RC_1RA0RF_1LB0LE_1RG---_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_---0RA_1LE0RE_1LA1LB_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_---0LA_1RE0LE_1RA1RB_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE1RA_1RA0LD_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RB_1RE1LA_1LA0RD_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1808_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1LD_1LE0LA_0LF1LB_1RA1LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1RD_1RE0RA_0RF1RB_1LA1RE_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_15 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RA1LA_1RG1RE_0RF---_0RD0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_1LA1RA_1LG1LE_0LF---_0LD0RG_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1808_16 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RG0LD_1LA1LD_0RF1LF_---0RC_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0LG0RD_1RA1RD_0LF1RF_---0LC_1RG0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_17 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1RC_1LA1LE_0LC1LA_---0RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1LC_1RA1RE_0RC1RA_---0LG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_18 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RG1LD_1RE0LC_0RA0LA_1RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1LG1RD_1LE0RC_0LA0RA_1LD1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_19 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LD0LC_1RE1RD_1LF0RE_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0RD0RC_1LE1LD_1RF0LE_1LA0RF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_20 : ~halts (TM_from_str "1RB0LD_1RC0LE_0RD1RC_1LA1RA_1LB0RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_0LD1LC_1RA1LA_1RB0LF_1LE1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_21 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_1RF1LA_1RG1LD_1LE0RE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA---_1LF1RA_1LG1RD_1RE0LE_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_22 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RG_1LE1RD_1LA1LF_1LD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LG_1RE1LD_1RA1RF_1RD0RA_---1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1RA1RG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1LA1LG_1RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1808_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_1LB1LD_---0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_1RB1RD_---0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
