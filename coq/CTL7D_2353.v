(* CTL7D_2353.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2353) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1RD_1LC0LE_1RB1LE_---0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1LD_1RC0RE_1LB1RE_---0RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_01 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1RC0RE_1LF1RB_1LA0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1LC0LE_1RF1LB_1RA0RA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_02 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD---_0LE1LE_1LF1RB_1LA0LA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD---_0RE1RE_1RF1LB_1RA0RA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LA1RD_1LA1RE_1LF0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RA1LD_1RA1LE_1RF0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LC_1LE0LA_1LF---_1RA1LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RC_1RE0RA_1RF---_1LA1RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1RE---_1LC1RE_1RG1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1LE---_1RC1LE_1LG1RF_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA---_0RB1LA_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RB_1RA---_0LB1RA_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_07 : ~halts (TM_from_str "1RB0LF_1LC1LC_0LD1LB_0RE0LC_1RE0RA_1RG0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_0RD1RB_0LE0RC_1LE0LA_1LG0LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_08 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RG0RD_1LE1RE_1LA1RC_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1LG0LD_1RE1LE_1RA1LC_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_09 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0RF_0LB1LF_0RG0LA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1RE0LF_0RB1RF_0LG0RA_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_10 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_0RC1LF_1RC0LA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_0LC1RF_1LC0RA_1LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD1RE_0LA1LD_---0RA_1RB1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0RD1LE_0RA1RD_---0LA_1LB1RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_12 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_0RE0RB_1LF0LB_1LA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD0LG_0LE0LB_1RF0RB_1RA1RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0RA0LE_1LG1LC_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0LA0RE_1RG1RC_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RF_0RA0LE_0LD1LE_0LG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LF_0LA0RE_0RD1RE_0RG1LF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_1LE1RE_0RG1LF_0LA1LA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_1RE1LE_0LG1RF_0RA1RA_1LF1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_0LE0RE_0LA1RF_1LA0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_0RE0LE_0RA1LF_1RA0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2353_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LD_0LE0RA_1RF1LG_1LA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0RD_0RE0LA_1LF1RG_1RA0RC_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE0LE_1LF1RB_0LA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE0RE_1RF1LB_0RA1RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_19 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD1RB_1RG1LE_---0LA_1LD1LA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD1LB_1LG1RE_---0RA_1RD1RA_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_20 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD1RC_1LE1RB_0LB---_1LG1LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD1LC_1RE1LB_0RB---_1RG1RE_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_21 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0LG_0RB1LE_1LD1LF_0LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0RG_0LB1RE_1RD1RF_0RE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_22 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LG0RE_1LF1RB_1LA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RG0LE_1RF1LB_1RA0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2353_23 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD0RA_1LE1LD_1RC1LG_0RD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD0LA_1RE1RD_1LC1RG_0LD0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2353_24 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE0LA_0LF---_0LA1LD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE0RA_0RF---_0RA1RD_1RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
