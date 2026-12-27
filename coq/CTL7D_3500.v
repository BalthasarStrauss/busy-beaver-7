(* CTL7D_3500.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3500) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_0RF1RE_0LC1LE_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1RC_0LF1LE_0RC1RE_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_01 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1RF1LA_1LC0LF_1RG1RC_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LG_1LF1RA_1RC0RF_1LG1LC_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_02 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_1LE0LD_1RA0LF_0LG1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_1RE0RD_1LA0RF_0RG1RC_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_03 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0LD_1RE0LC_1LD0RF_1RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0RD_1LE0RC_1RD0LF_1LG---_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LC1RD_1RE---_1LF0RG_0LG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RC1LD_1LE---_1RF0LG_0RG0RF_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LE1RD_0LA0LF_1RA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RE1LD_0RA0RF_1LA1RA_0RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RG_0RF0LA_0LD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA0LG_0LF0RA_0RD0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RF_1RA1LE_0LD0LE_1RC1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LF_1LA1RE_0RD0RE_1LC1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_---0LA_1LA0LA_1RG0RC_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RB_---0RA_1RA0RA_1LG0LC_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE0RA_0LE0LF_0LA1RD_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1RE0LA_0RE0RF_0RA1LD_0LD1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RD1LA_1RF0LA_1RB---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LD1RA_1LF0RA_1LB---_1RD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_11 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD1RF_1LA1LD_1LB0LG_0RF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0RD1LF_1RA1RD_1RB0RG_0LF0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RG_---0LA_1LF0LD_1LB1LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LG_---0RA_1RF0RD_1RB1RG_0RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3500_13 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_---0LA_1LF0RE_1LA0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_---0RA_1RF0LE_1RA0RG_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LF1LD_1RG0RD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RF1RD_1LG0LD_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3500_15 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RD_0RA0LA_0RB0LB_0LE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LD_0LA0RA_0LB0RB_0RE0LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_16 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LF_0RE0LD_1LB1RA_---0LC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1RF_0LE0RD_1RB1LA_---0RC_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_17 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD0RB_1RE0LA_1RC0RD_1RD1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD0LB_1LE0RA_1LC0LD_1LD1RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_18 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RG1RE_1LF0RA_0LC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LG1LE_1RF0LA_0RC1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_19 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC0RB_0RE1RD_1LB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC0LB_0LE1LD_1RB1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_20 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LC1RD_1RE0RF_1LF0LB_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_0RC1LD_1LE0LF_1RF0RB_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_21 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE1RD_1RE0RF_1LF0LB_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LE1LD_1LE0LF_1RF0RB_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_22 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LB_1LA0LD_0RA0RE_1LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0RD1RB_1RA0RD_0LA0LE_1RC1RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_23 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1RF_1LA0LE_1RB0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1LF_1RA0RE_1LB0RG_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3500_24 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0LB_0RE1RC_1LE0RA_1LG---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0RB_0LE1LC_1RE0LA_1RG---_1RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
