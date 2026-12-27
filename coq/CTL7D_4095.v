(* CTL7D_4095.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4095) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_00 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA0LD_1RE0LE_0RB0LG_0RF1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA0RD_1LE0RE_0LB0RG_0LF1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_01 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RA0LD_1RE0LE_0RB0LG_0RF1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1LA0RD_1LE0RE_0LB0RG_0LF1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RD0LC_0LA0RE_0RF0LF_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_1LD0RC_0RA0LE_0LF0RF_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1LF0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1RF0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0LC_1LA1RF_---0LF_0RB1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0RC_1RA1LF_---0RF_0LB1RG_1RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RF_1LE0RG_1RA0LE_1RE0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LF_1RE0LG_1LA0RE_1LE0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1LA0LE_1LD0LE_1LB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1RA0RE_1RD0RE_1RB1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0LG_0RA0LE_1LF---_1RC0LC_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0RG_0LA0RE_1RF---_1LC0RC_0RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_08 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LC_0RA0LE_0LD0LB_0RG---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RC_0LA0RE_0RD0RB_0LG---_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RA_1RE1LA_0LF---_0LA1LB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0LA_1LE1RA_0RF---_0RA1RB_0RE1RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_10 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LD1LA_0RG1LE_---0LF_1RD0LD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RD1RA_0LG1RE_---0RF_1LD0RD_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RE_1LA0LF_0LG0LB_---0RA_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD1LE_1RA0RF_0RG0RB_---0LA_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_12 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RF_1RE1LD_0LA0RG_---1RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD1LF_1LE1RD_0RA0LG_---1LG_1LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_13 : ~halts (TM_from_str "1RB1LB_0LC---_1LE1LD_1LC0LE_1LF0RF_0RG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_1RE1RD_1RC0RE_1RF0LF_0LG0RA_1LE1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4095_14 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RF1LD_1RE1LA_---1RF_1RG1RF_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LF1RD_1LE1RA_---1LF_1LG1LF_0RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_15 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LG1LD_1RE1LA_---1RF_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1RG1RD_1LE1RA_---1LF_1LG0LC_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4095_16 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RF1LD_1RE1LA_---1LF_1RG1RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LF1RD_1LE1RA_---1RF_1LG1LF_0RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_17 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RC0LD_1LA---_1RF0RA_1LG1LB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0LC0RD_1RA---_1LF0LA_1RG1RB_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_18 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RD1LC_1RE0LD_1RA1RG_1RC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1LD1RC_1LE0RD_1LA1LG_1LC1RA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_19 : ~halts (TM_from_str "1RB1LB_0LC1LB_1RD1LA_0RE0LC_1LC1RF_---0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RB_1LD1RA_0LE0RC_1RC1LF_---0LG_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_20 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_21 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD0LD_1RE1LG_1LF0LA_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1LD0RD_1LE1RG_1RF0RA_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_22 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RE1RA_1LB1LC_---0RF_1RG0RC_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1LE1LA_1RB1RC_---0LF_1LG0LC_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE0LD_0RB0LG_0LF1RC_1LA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RE0RD_0LB0RG_0RF1LC_1RA1RB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4095_24 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1RF1RE_1RB1RF_1RG0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1LF1LE_1LB1LF_1LG0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
