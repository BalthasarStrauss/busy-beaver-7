(* CTL7D_1403.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1403) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RF0RE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LF0LE_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_01 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RE_1LF0LC_1LC0LD_1RA1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LE_1RF0RC_1RC0RD_1LA1RD_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_0LA1LE_0LF0LE_1RF1RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_0RA1RE_0RF0RE_1LF1LA_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_03 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1LG1RE_1RF0LF_0RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1RG1LE_1LF0RF_0LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RD_0LA1LB_1LF0LB_1LA---_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD1LD_0RA1RB_1RF0RB_1RA---_0LA1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD0LC_1RE1RA_1LC1LF_---1LE_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD0RC_1LE1LA_1RC1RF_---1RE_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_06 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_0LE0RA_1LF0RD_1LG0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_0RE0LA_1RF0LD_1RG0RE_0RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LE1LE_1RB0LF_1LE0LE_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RE1RE_1LB0RF_1RE0RE_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RE_0LC---_1LF0RG_1RB0LE_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LE_0RC---_1RF0LG_1LB0RE_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LE_0LC---_1LF0LC_1RA0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD1RE_0RC---_1RF0RC_1LA0RE_1RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_10 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LE_1LC---_1RF0LC_1RA1RF_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RE_1RC---_1LF0RC_1LA1LF_1LE1LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1403_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD0LA_1LE0RE_1RA0LF_0LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD0RA_1RE0LE_1LA0RF_0RD0RF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1LE_0LE---_0LC1LF_1RA0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD1RE_0RE---_0RC1RF_1LA0RC_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_14 : ~halts (TM_from_str "1RB1LA_0LA0LC_---0LD_1LE1LB_0RF1RE_1LF1LG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---0RD_1RE1RB_0LF1LE_1RF1RG_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_15 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RG_1LE0LD_---1LF_1LA0LC_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1LG_1RE0RD_---1RF_1RA0RC_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_16 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD1LD_0RE0LA_1LE1RF_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_0LD1RD_0LE0RA_1RE1LF_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_17 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0LG_0LE1RF_0LA1LE_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0RG_0RE1LF_0RA1RE_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_18 : ~halts (TM_from_str "1RB1LA_0LC1LB_1LE0LD_1LA---_1RF0RG_1LE0RE_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_1RE0RD_1RA---_1LF0LG_1RE0LE_0LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_19 : ~halts (TM_from_str "1RB1LA_0LC1LD_0LF1LA_---0LE_1RC0LG_1LE1RG_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_0RF1RA_---0RE_1LC0RG_1RE1LG_0LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_20 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LG_1LC1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RG_1RC1RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_21 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LC_1LE1LG_0RB1LF_0LC---_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RC_1RE1RG_0LB1RF_0RC---_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA0LE_1LF1RE_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA0RE_1RF1LE_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_---0LA_1LG0RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_---0RA_1RG0LD_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1403_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_---0RF_1RD1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_---0LF_1LD1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
