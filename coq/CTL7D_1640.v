(* CTL7D_1640.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1640) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LB_0LE1RF_0RF---_1RG0LB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RB_0RE1LF_0LF---_1LG0RB_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LE1LC_1RB1LG_1RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_1RE1RC_1LB1RG_1LB0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LB_1LE0RC_0LA1LA_1RE0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RB_1RE0LC_0RA1RA_1LE0LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_03 : ~halts (TM_from_str "1RB0LG_1LC1LA_---1LD_1RE0LD_0RF1RC_1LG1RF_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_---1RD_1LE0RD_0LF1LC_1RG1LF_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1640_04 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RE0LD_0LB1LD_0LD0RF_0RF1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LE0RD_0RB1RD_0RD0LF_0LF1LC_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1640_05 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LF0LD_1LA---_1RB1LB_1RG1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RF0RD_1RA---_1LB1RB_1LG1LA_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LE0LD_0RC1LD_0LF1RC_1RE1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RE0RD_0LC1RD_0RF1LC_1LE1RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_1LE0LA_1RF0LD_1RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_1RE0RA_1LF0RD_1LA0LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_08 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA1LA_---1RE_0RF0LG_0LA1RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA1RA_---1LE_0LF0RG_0RA1LC_1LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_09 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_1LB0RC_1LF0LD_0LA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_1RB0LC_1RF0RD_0RA0RE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0LB_1RF0RF_0RA0LC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1RA0RB_1LF0LF_0LA0RC_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LA0LC_0RG0RF_0RC0LE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_1RA0RC_0LG0LF_0LC0RE_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1RE1LC_0RA1RF_0LB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1LE1RC_0LA1LF_0RB1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_0LE0RA_0RF---_0RB0RD_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_0RE0LA_0LF---_0LB0LD_0RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RB0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LB0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF1LD_0LE1RA_1LA1LE_0RB0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF1RD_0RE1LA_1RA1RE_0LB0RD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_16 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RE1RD_1RF1LE_0RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1LE1LD_1LF1RE_0LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_17 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD---_0LA0RE_1LG1RF_1LG0RB_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD---_0RA0LE_1RG1LF_1RG0LB_0RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_18 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD0LB_0RA1LE_---1LF_0LG1RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD0RB_0LA1RE_---1RF_0RG1LD_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_19 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RC_1RE---_1RF0RE_1LA0LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LC_1LE---_1LF0LE_1RA0RC_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_21 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RB_1LF1LE_0LA0LD_1RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LB_1RF1RE_0RA0RD_1LB1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_22 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LC0RD_1RA0LE_1LF---_1LA0LB_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RC0LD_1LA0RE_1RF---_1RA0RB_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_23 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD---_1RB0RE_1LF0LG_1LE1RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD---_1LB0LE_1RF0RG_1RE1LE_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1640_24 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LB_1RE1LB_1LF0RB_---1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RB_1LE1RB_1RF0LB_---1RG_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
