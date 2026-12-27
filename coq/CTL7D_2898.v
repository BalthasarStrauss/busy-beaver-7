(* CTL7D_2898.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2898) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LE1LC_1RF0RC_1RG0LG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0RD_1RE1RC_1LF0LC_1LG0RG_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_01 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF---_0LF1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF---_0RF1LG_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_02 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LG1LD_1RA0LF_1RA0LD_1LD0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RG1RD_1LA0RF_1LA0RD_1RD0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA1LD_1RA0LF_1RG0LC_1LD0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA1RD_1LA0RF_1LG0RC_1RD0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD1LD_1RA0LF_1RA0RB_1LD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LD1RD_1LA0RF_1LA0LB_1RD0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LG0LD_1LA0LE_1LC1LF_1RG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RG0RD_1RA0RE_1RC1RF_1LG---_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_1LE1LB_1RB1LF_0LC0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_1RE1RB_1LB1RF_0RC0RG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_07 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RE0LD_0LB1LG_0LD0RF_0RC1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LE0RD_0RB1RG_0RD0LF_0LC1LA_0RA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RF1LD_1RA0LD_1RD1LA_1LB0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LF1RD_1LA0RD_1LD1RA_1RB0LG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_09 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LB_0RE0RG_1LB1RF_1RD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RB_0LE0LG_1RB1LF_1LD1LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RC1LD_1LE0LF_1RA0LD_1LD0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LC1RD_1RE0RF_1LA0RD_1RD0LC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2898_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LB_0RA1RC_1RG1RF_0LC0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD1RB_0LA1LC_1LG1LF_0RC0LD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LB_0RE1RA_1RF1RD_1RB---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD1RB_0LE1LA_1LF1LD_1LB---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_13 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_1RE1RB_1RA1RD_1LG---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LF0RD_1LE1LB_1LA1LD_1RG---_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_14 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0RD_1RE0LA_1LF1RG_1LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1LD0LD_1LE0RA_1RF1LG_1RB0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_15 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RA0LC_1RB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LA0RC_1LB1RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_16 : ~halts (TM_from_str "1RB0RF_0LC---_1LG1LD_0LE0LD_1RE1RF_1LC0RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RG1RD_0RE0RD_1LE1LF_1RC0LF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_17 : ~halts (TM_from_str "1RB0RF_0LC0LF_---1RD_1LE1LG_1RA1LD_1LF1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_---1LD_1RE1RG_1LA1RD_1RF1LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2898_18 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE1RD_1RA0LA_1RE1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE1LD_1LA0RA_1LE1LG_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_19 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LC_0RE0LG_---1LF_1RG1LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RD1RC_0LE0RG_---1RF_1LG1RB_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_20 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1LD_1RB0LG_1RA0LB_0RD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LE1RD_1LB0RG_1LA0RB_0LD0LB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_21 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_22 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LB_1LE1LC_0RF0LB_0RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RB_1RE1RC_0LF0RB_0LG1LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2898_23 : ~halts (TM_from_str "1RB0RF_0LC1LF_1RD1LC_1LB0LE_1LG1LD_1RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_1LD1RC_1RB0RE_1RG1RD_1LA1RF_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2898_24 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG0RD_1LE0RF_1LA0LD_1LD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG0LD_1RE0LF_1RA0RD_1RD1LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
