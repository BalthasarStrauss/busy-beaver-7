(* CTL7D_599.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 599) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_1LE0LE_1RB0LD_0RG0LG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RE_1LB0RD_0LG0RG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_01 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LE_1LC1RA_1RF0LC_1RG0LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RE_1RC1LA_1LF0RC_1LG0RG_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_0LG0LE_0LC1RA_0RE0RC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_0RG0RE_0RC1LA_0LE0LC_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1RB0LC_0LC0LC_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1LB0RC_0RC0RC_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_599_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RF0LE_1RD0LD_0LC1RA_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LF0RE_1LD0RD_0RC1LA_0LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RD1LE_1RB0LF_1RA0LE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LD1RE_1LB0RF_1LA0RE_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0RE0LB_1RF1RA_1LC0LC_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0LE0RB_1LF1LA_1RC0RC_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0RE0LB_1RF1RG_1LC0LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0LE0RB_1LF1LG_1RC0RC_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_10 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LF_0RE0LD_1LE1RF_0RG0LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD0RF_0LE0RD_1RE1LF_0LG0RC_0RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_11 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RA_0LB0LE_1LF0LB_1RG0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LA_0RB0RE_1RF0RB_1LG0RC_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0RC_1LC0LB_1LC0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1LE0LC_1RC0RB_1RC0RG_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RA_0RG0LE_0LD1LF_0LE0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LA_0LG0RE_0RD1RF_0RE0RE_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RD_1RB1LE_1LF0RD_1LG0LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LD_1LB1RE_1RF0LD_1RG0RE_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RB_1LF1LE_1LB0LD_0LA0RG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LB_1RF1RE_1RB0RD_0RA0LG_0RE0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_16 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LF_1LE1RB_0LF0LE_1LA1LC_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD1RF_1RE1LB_0RF0RE_1RA1RC_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_17 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LA1LB_0RA1RE_1RF---_0RD1RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RA1RB_0LA1LE_1LF---_0LD1LG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_18 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LA0RD_1LE0RF_1LB1RD_0RG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_1RA0LD_1RE0LF_1RB1LD_0LG0LE_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_19 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD1LC_0LE1LG_0RA1RE_---0RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD1RC_0RE1RG_0LA1LE_---0LE_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_20 : ~halts (TM_from_str "1RB0LA_0RC---_0LD0LF_1RE0LC_1LF1RC_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0RD0RF_1LE0RC_1RF1LC_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_21 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LE_0RE1RG_1LF1RE_1LG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RE_0LE1LG_1RF1LE_1RG0RA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_599_22 : ~halts (TM_from_str "1RB0LA_0RC0RC_1LD0RA_1LE1LG_1RC1LF_0LD1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LC_1RD0LA_1RE1RG_1LC1RF_0RD1LA_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_599_23 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LC1LA_1RE0RG_0RF0RA_0LG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RC1RA_1LE0LG_0LF0LA_0RG1RD_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_599_24 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD0RA_0LE0LD_1LA1LF_1LG---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD0LA_0RE0RD_1RA1RF_1RG---_0LG0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
