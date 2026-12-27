(* CTL7D_6079.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6079) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_00 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RG_1LE0RE_0RA0LB_1LC0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LG_1RE0LE_0LA0RB_1RC0LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6079_01 : ~halts (TM_from_str "1RB1RA_0RC1LF_1LD0LE_1LE0LF_0RA1LC_1LG0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1RD0RE_1RE0RF_0LA1RC_1RG0LF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_02 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RA1LD_1LG1LE_0LA1RF_1LG0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LA1RD_1RG1RE_0RA1LF_1RG0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_03 : ~halts (TM_from_str "1RB1RA_1LC0LF_---0RD_1LF1RE_1LB0RA_1RD0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_---0LD_1RF1LE_1RB0LA_1LD0RG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_04 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1LB0LD_1RA---_0RF0RG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1RB0RD_1LA---_0LF0LG_0LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_05 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG0LD_0RE0RF_0RA---_1LC0LF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG0RD_0LE0LF_0LA---_1RC0RF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_1LE0LF_0RA0LD_0RD1LB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_1RE0RF_0LA0RD_0LD1RB_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE0RD_1LC1RC_0RF1LB_0RA1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RE0LD_1RC1LC_0LF1RB_0LA1RD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_0RA1LE_0LF1LB_0RF0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LD1RD_0LA1RE_0RF1RB_0LF0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6079_09 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1LD1LF_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1RD1RF_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6079_10 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1RA0LF_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1LA0RF_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_11 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD1LB_0RA0RA_1RD0LF_0LG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD1RB_0LA0LA_1LD0RF_0RG0RB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6079_12 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LF_---0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RF_---0LG_1LB1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_13 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RG0LD_0LE0RD_1LF---_1LB0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0LG0RD_0RE0LD_1RF---_1RB0RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_14 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA1LC_1LE0RB_0RD1LF_1LG---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RA1RC_1RE0LB_0LD1RF_1RG---_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6079_15 : ~halts (TM_from_str "1RB1RA_1LC1RF_---1LD_0LE0LG_0RF0LE_1LG0RA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---1RD_0RE0RG_0LF0RE_1RG0LA_1RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_16 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LG_0RF1LC_1LD0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RA0RD_1RE1RG_0LF1RC_1RD0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_17 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_0RA1LE_1RG0LF_0RG0LB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_0LA1RE_1LG0RF_0LG0RB_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_18 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LE_1RE1LF_1RF1LG_1LC---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RE_1LE1RF_1LF1RG_1RC---_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_19 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LC1LD_1RG0LE_1LF1LD_0RB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RC1RD_1LG0RE_1RF1RD_0LB1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_20 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0LF_0RE0LD_1RA0RG_---1LC_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RA_1RD0RF_0LE0RD_1LA0LG_---1RC_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_21 : ~halts (TM_from_str "1RB1RB_0RC0LF_0RD1LC_1LD1LE_1RA0LB_0RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_0LD1RC_1RD1RE_1LA0RB_0LG1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_22 : ~halts (TM_from_str "1RB1RB_0RC1LE_1RD0RB_1LB1RC_0LF---_1LF1LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RE_1LD0LB_1RB1LC_0RF---_1RF1RG_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_23 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RA1RD_---1RE_1LF0RE_1LG1LB_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0LA1LD_---1LE_1RF0LE_1RG1RB_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6079_24 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RA_0LE0LD_1LF0LB_1RE1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LA_0RE0RD_1RF0RB_1LE1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
