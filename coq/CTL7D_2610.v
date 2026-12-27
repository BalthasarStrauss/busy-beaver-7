(* CTL7D_2610.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2610) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RB_1LF0LE_1LD1LD_1RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LB_1RF0RE_1RD1RD_1LA0RD_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2610_01 : ~halts (TM_from_str "1RB0RF_1RC1LC_1RD1LD_0LE1RA_0LB1LE_0RG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1LD1RD_0RE1LA_0RB1RE_0LG1LD_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_02 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RB_1LB0LE_1LE1LD_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0LB_1RB0RE_1RE1RD_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_03 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RA_1RA1LE_---0LF_1LG1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LA_1LA1RE_---0RF_1RG1RD_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_04 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1LE0LC_1LF0LF_1RC0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD0LA_1RE0RC_1RF0RF_1LC0RE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_05 : ~halts (TM_from_str "1RB0RG_0LC0LB_1LD1LA_0LE1LD_1RF0LF_1RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_1RD1RA_0RE1RD_1LF0RF_1LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_06 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LD1LA_0LE1LD_1RF0LF_1RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1RD1RA_0RE1RD_1LF0RF_1LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_07 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD1LB_1LE1LC_0RF0LB_---1RA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RD1RB_1RE1RC_0LF0RB_---1LA_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2610_08 : ~halts (TM_from_str "1RB0RG_0LC1RF_---0RD_1LE1LD_1LA0LD_0RB0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---0LD_1RE1RD_1RA0RD_0LB0RA_1LA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0LE0RG_0LA1LF_1LD0LB_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0RE0LG_0RA1RF_1RD0RB_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_10 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LC0LD_1RE1RG_1LF0RA_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_0RC0RD_1LE1LG_1RF0LA_0RA0RE_0RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RD_0LE0LD_1RF0LF_1RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LD_0RE0RD_1LF0RF_1LA0RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_12 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1RF_1LE0LE_1RB0LD_---0RA_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD1LF_1RE0RE_1LB0RD_---0LA_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_13 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LB0RD_1RC1LD_1LE0LF_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RB0LD_1LC1RD_1RE0RF_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_14 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0RA_1LB1LF_0LD0LE_1LA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD0LA_1RB1RF_0RD0RE_1RA1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_15 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RE_1LE---_1LG1LF_1LC0RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1LE_1RE---_1RG1RF_1RC0LF_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_16 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LC1LD_0RB1RE_1RA0LF_0LE1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RC1RD_0LB1LE_1LA0RF_0RE1RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_17 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LE1LD_1LB---_1LF1RD_1RA1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RE1RD_1RB---_1RF1LD_1LA1RG_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0RD_1LE0LB_1RE0RF_0LC1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0LD_1RE0RB_1LE0LF_0RC1LF_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2610_19 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RE0LD_1RC0LC_0LB1RF_1RA---_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0LE0RD_1LC0RC_0RB1LF_1LA---_0LG1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_---0LD_1RA0LF_1RA0RG_1LG0LC_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_---0RD_1LA0RF_1LA0LG_1RG0RC_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_0LE0RC_1LA1LD_1RA1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_0RE0LC_1RA1RD_1LA1RF_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_22 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_0LE0LB_1LF1LA_1LG0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_0RE0RB_1RF1RA_1RG0LD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA1LD_0RE0LC_1RF0LF_1LC---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA1RD_0LE0RC_1LF0RF_1RC---_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2610_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RB0LD_1RE0LC_0RF0LA_1RA1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LB0RD_1LE0RC_0LF0RA_1LA1LD_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
