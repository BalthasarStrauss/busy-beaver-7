(* CTL7D_4047.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4047) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LC1RD_0RG1RE_1RF0LA_1RA0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RC1LD_0LG1LE_1LF0RA_1LA0LF_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_01 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LE1LF_---0RF_1LG0RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RE1RF_---0LF_1RG0LD_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_02 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LG_0LD0LF_---0RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RG_0RD0RF_---0LE_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4047_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA---_0LC0RA_0LF1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0RF_1RA---_0RC0LA_0RF1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RF_0LA1LE_1RB0LF_1LG0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LF_0RA1RE_1LB0RF_1RG0RD_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_05 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD1RC_0LE1RF_0LG1LB_0LF0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1LD1LC_0RE1LF_0RG1RB_0RF0LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1LA0LF_0LC1RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1RA0RF_0RC1LE_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1RE1LB_1LE1LF_1LD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1LE1RB_1RE1RF_1RD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RD1LE_0LC1LF_0RF0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LD1RE_0RC1RF_0LF0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LA1RE_---1LF_0RF0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RA1LE_---1RF_0LF0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4047_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF0LD_1LE0LA_1RD0LC_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF0RD_1RE0RA_1LD0RC_1RG0RB_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1LE0LF_0LC0LA_1LG1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1RE0RF_0RC0RA_1RG1RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4047_12 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LE0LD_1RA1LC_1LG0LF_---0LC_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RE0RD_1LA1RC_1RG0RF_---0RC_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_13 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LD0LC_1LE1LD_1RF---_1RA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_0RD0RC_1RE1RD_1LF---_1LA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RA0LD_1RE0LE_0RB1LG_0RF1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1LA0RD_1LE0RE_0LB1RG_0LF1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RE0LD_1RC1RF_1LA0RD_0LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1LE0RD_1LC1LF_1RA0LD_0RG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_16 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1RB0RF_0LA1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1LB0LF_0RA1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA0RD_---1LE_1RF0LG_0RC0RB_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA0LD_---1RE_1LF0RG_0LC0LB_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_---1RB_0RF0RD_1LF1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_---1LB_0LF0LD_1RF1RG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_19 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LD0LC_1LE0LF_0LF---_1RG0RB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0RD0RC_1RE0RF_0RF---_1LG0LB_1LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_20 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LD_1RE0RF_0LF0RG_---0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RD_1LE0LF_0RF0LG_---0RA_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_21 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_0RE0RA_1RF1LG_1LG---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_0LE0LA_1LF1RG_1RG---_0RA1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_22 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_1RE0RF_1LA1LB_0RG---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_1LE0LF_1RA1RB_0LG---_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_23 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1LA0LF_1LG1LD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---0RE_1RA0RF_1RG1RD_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4047_24 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1LG0LF_0LB1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---0RE_1RG0RF_0RB1RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
