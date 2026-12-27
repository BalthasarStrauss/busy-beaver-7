(* CTL7D_2873.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2873) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD0LC_1LE0RB_1RG1RA_0LB0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LD0RC_1RE0LB_1LG1LA_0RB0RF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA1LB_0RA0LB_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LG0RD_1RA1RB_0LA0RB_0RD0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2873_02 : ~halts (TM_from_str "1RB1LF_1LC1RF_---0LD_1LE0LA_1LF0LC_1RA0RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_---0RD_1RE0RA_1RF0RC_1LA0LG_0RE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_03 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RE_0RA1LE_1LD1RA_0LC0RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0RD0LE_0LA1RE_1RD1LA_0RC0LG_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_04 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0LG_1LC1RB_1LC0LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0RG_1RC1LB_1RC0RA_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LC1RD_1LA0RE_1LB1RB_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RC1LD_1RA0LE_1RB1LB_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RA_0RA1LB_1LF0LD_1RG0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LA_0LA1RB_1RF0RD_1LG0RD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RE_1LE1RC_1RA0LB_1LG0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LE_1RE1LC_1LA0RB_1RG0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LF_1RE1RG_0RF---_1LC0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RF_1LE1LG_0LF---_1RC0RD_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RD_1RE0LB_---0RF_1LG0LA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LD_1LE0RB_---0LF_1RG0RA_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_12 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0LA_0RE0LD_1RF1RG_1LD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0RA_0LE0RD_1LF1LG_1RD1RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_13 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RG_1RE0LD_1LA1LC_1LD0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LG_1LE0RD_1RA1RC_1RD0LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_14 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LF_1RE0RC_1LC0RG_1LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0RF_1LE0LC_1RC0LG_1RC0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_15 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1LE_1LB0RD_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1RE_1RB0LD_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_16 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1LE_1LB1RC_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1RE_1RB1LC_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_17 : ~halts (TM_from_str "1RB1LG_0LC0LG_1LB1RD_1RE---_1RF0LG_1RC0RE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RG_1RB1LD_1LE---_1LF0RG_1LC0LE_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_18 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_1RE---_1LB0RE_0RG1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_1LE---_1RB0LE_0LG1RG_0RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_19 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_1LE---_1LA1LF_1RA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_1RE---_1RA1RF_1LA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_20 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0LA_---0LF_1RC0LA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0RA_---0RF_1LC0RA_0RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_21 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LA0LD_1LF0LE_1LB---_0RA0LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RA0RD_1RF0RE_1RB---_0LA0RD_1LG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_22 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0LC_1RE1LD_1RG0RF_1RA0LB_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LD0RC_1LE1RD_1LG0LF_1LA0RB_0RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_23 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LC_1RA0LA_0RB0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RC_1LA0RA_0LB0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2873_24 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD0LB_0RA1RE_1RC1RG_1RF1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LD0RB_0LA1LE_1LC1LG_1LF1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
