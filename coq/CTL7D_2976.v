(* CTL7D_2976.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2976) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_0RA0LF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_0LA0RF_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RD1RD_1LA0LA_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LD1LD_1RA0RA_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_1RE0LA_1LA0RA_1RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA1LC_1LE0RA_1RA0LA_1LG0RD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD1RG_1RE1LA_---0RF_0RD1RG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RD1LG_1LE1RA_---0LF_0LD1LG_1RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_05 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RG_1LE1LD_1RF1LB_---0RB_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LG_1RE1RD_1LF1RB_---0LB_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA---_1RG1LE_0LF0RF_1RD0LB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA---_1LG1RE_0RF0LF_1LD0RB_1LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RF_0RE1LE_0LF1LA_0RC0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA0LF_0LE1RE_0RF1RA_0LC0RB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_08 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RF_---0LE_0RC0LB_1LG0RC_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA1LF_---0RE_0LC0RB_1RG0LC_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LC_1LE0LG_0LF---_1LA0LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RC_1RE0RG_0RF---_1RA0RF_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_1RG0LF_1LG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_1LG0RF_1RG0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RG_0LA1LE_0RF1LA_---0LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LG_0RA1RE_0LF1RA_---0RA_0LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LF_1LC1LA_1RD0RD_1LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RF_1RC1RA_1LD0LD_1RG0RD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_1LG1LE_0LF0LA_1LA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_1RG1RE_0RF0RA_1RA1LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RE0LE_1RA0LD_0RG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LE0RE_1LA0RD_0LG0RF_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2976_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0LC0LE_0RD1RE_1RB1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LG_0RC0RE_0LD1LE_1LB1LF_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RE_1LB1LA_1RA0RF_0LA1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0LE_1RB1RA_1LA0LF_0RA1RD_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0RF1LE_0RB1LC_---1LA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LF_0LF1RE_0LB1RC_---1RA_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_0LE0RE_1LB1LE_0LA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LF_0RE0LE_1RB1RE_0RA1LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0LC_1RE1RG_1RF0RA_0LB1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0RC_1LE1LG_1LF0LA_0RB1RE_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_20 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_1LF0LA_0LG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_1RF0RA_0RG---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_22 : ~halts (TM_from_str "1RB1LE_0LC0LE_1LA0RD_1LE0RF_1LB1RD_1RG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_1RA0LD_1RE0LF_1RB1LD_1LG0LE_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_23 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RG_1LA1LC_1RF0LA_1RA0LF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LG_1RA1RC_1LF0RA_1LA0RF_0LE1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2976_24 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RE_1RB1RG_1RF1LA_---0RD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LE_1LB1LG_1LF1RA_---0LD_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
