(* CTL7D_3403.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3403) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_00 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LB_0RA1RE_---1RF_1RG1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RB_0LA1LE_---1LF_1LG1LD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_01 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3403_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB1LD_1RC1LB_0LD0RF_0RG---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB1RD_1LC1RB_0RD0LF_0LG---_1LE1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_03 : ~halts (TM_from_str "1RB0RG_1LC0LG_---1LD_0LE1LD_1RF0LB_1LF1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_---1RD_0RE1RD_1LF0RB_1RF1LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RG1LD_0LE1LF_1RA1LD_0RG1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0LG1RD_0RE1RF_1LA1RD_0LG1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB1LD_1RC0LE_1RF0LD_1RA---_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LB1RD_1LC0RE_1LF0RD_1LA---_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE1RD_0LB1LD_1RF0LE_0RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0LE1LD_0RB1RD_1LF0RE_0LA0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3403_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_0LC0RF_1RA1RG_0LB---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA0RD_0RC0LF_1LA1LG_0RB---_0LD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF0LC_0LC1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF0RC_0RC1RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA1LD_1LE0LE_0LC0LF_1RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA1RD_1RE0RE_0RC0RF_1LA0LE_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3403_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE1LD_0LB0LF_1RA0LE_1RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE1RD_0RB0RF_1LA0RE_1LA1LC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_11 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_0LE1LF_1RA1LG_1LG0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_0RE1RF_1LA1RG_1RG0RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_12 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1LD_0RE0LC_---0LC_1RA0RE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1RD_0LE0RC_---0RC_1LA0LE_1RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_13 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1LE1LD_0LB1LE_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1RE1RD_0RB1RE_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_0RF1LF_1LA---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_0LF1RF_1RA---_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE1LD_1LC1LB_---0RF_1RA1LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE1RD_1RC1RB_---0LF_1LA1RG_1LE0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE0LD_0LF1LC_1RF0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0RE0RD_0RF1RC_1LF0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_17 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LC_1RD1LB_1RF0RB_1RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RC_1LD1RB_1LF0LB_1LA1RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_18 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_1RE0LG_---1RB_1RA0LA_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1RD_1LE0RG_---1LB_1LA0RA_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_19 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0LF_1RE0RF_1RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0RF_1LE0LF_1LA0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_20 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LC_1LE0RF_1LC0LE_1LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1LD0RC_1RE0LF_1RC0RE_1RC1LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_21 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LE_1RF1LC_1LC0LD_1LF1LA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RE_1LF1RC_1RC0RD_1RF1RA_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_22 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_23 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3403_24 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RB_1RE1LB_1LB0RE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0LB_1LE1RB_1RB0LE_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
