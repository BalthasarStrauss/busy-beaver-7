(* CTL7D_5898.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5898) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_00 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LC0LD_1LE1LD_0RF1RG_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_1RC0RD_1RE1RD_0LF1LG_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1LA_1RE0RE_0LG1RF_0LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1RA_1LE0LE_0RG1LF_0RB0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_0LG1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LD_---0LB_0RG1LG_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_1LA1RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LD_---0LB_1RA1LG_1RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1RD_1RF0RB_1LA1LE_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1LD_1LF0LB_1RA1RE_---0LG_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD1RC_0LE0LD_1RF0LC_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD1LC_0RE0RD_1LF0RC_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RB---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_1RE0RF_0LB---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5898_07 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LE1RD_0RF0RB_0RD0LC_1RA---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_0RE1LD_0LF0LB_0LD0RC_1LA---_1LC1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5898_08 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RF_0RF1LE_1LA1LC_0RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0RD1LF_0LF1RE_1RA1RC_0LG1LB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5898_09 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RF_0RF1LE_1LE1LC_0RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0RD1LF_0LF1RE_1RE1RC_0LG1LB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_10 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_0RE1LF_0LA0RC_1RF0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_0LE1RF_0RA0LC_1LF0LG_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_11 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LB0LF_0RG1RE_1RG1RA_1LD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RB0RF_0LG1LE_1LG1LA_1RD1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_12 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0LF_1RG0LB_1LA1LB_---0RD_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0RF_1LG0RB_1RA1RB_---0LD_0LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_13 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD0LE_1RG1RA_1LF1LE_0RG1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD0RE_1LG1LA_1RF1RE_0LG1LD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_14 : ~halts (TM_from_str "1RB1LD_0LB0LC_1LA1RD_0RE0LG_1RF0RE_1RC---_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0RC_1RA1LD_0LE0RG_1LF0LE_1LC---_0LG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_15 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RD1RC_0RE0RD_1LF1LG_0LF1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_1LD1LC_0LE0LD_1RF1RG_0RF1RC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_16 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1RF---_0RB0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE1RD_1LF---_0LB0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_17 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA1RC_1LE0LA_1RF0RG_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_1RA1LC_1RE0RA_1LF0LG_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_18 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD0LC_0RB0LE_1LF---_1RB0LG_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD0RC_0LB0RE_1RF---_1LB0RG_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_19 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD0LC_1RE1LA_---1RF_0RD0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD0RC_1LE1RA_---1LF_0LD0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_20 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RB0LC_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LB0RC_0RF---_1LG0LG_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_21 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RC_1LE1LB_1LF---_1RF0RG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LC_1RE1RB_1RF---_1LF0LG_0LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_22 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RF_1LE0LD_0RC0RG_1RE1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LF_1RE0RD_0LC0LG_1LE1LC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_23 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA1RA_1RE0LD_1LF0LG_---1LA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA1LA_1LE0RD_1RF0RG_---1RA_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5898_24 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_0RC1LE_1LF0LA_0RG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_0LC1RE_1RF0RA_0LG---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
