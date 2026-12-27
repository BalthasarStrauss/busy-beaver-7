(* CTL7D_2758.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2758) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LA1RD_0LG0RE_1RF1LC_0RB1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RA1LD_0RG0LE_1LF1RC_0LB1RE_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RA_0LF1LA_0RG0RC_1RC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LA_0RF1RA_0LG0LC_1LC0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2758_02 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RD_0RC1LE_0LF0RD_1RA1LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---0LD_0LC1RE_0RF0LD_1LA1RF_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RG_0LC1LA_1RF1LE_---0RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LG_0RC1RA_1LF1RE_---0LA_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RB_1LB0RA_1LB0LF_1LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LB_1RB0LA_1RB0RF_1RG0RE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RE_1RE0LA_1RB0RC_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LE_1LE0RA_1LB0LC_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_1RB0LE_0RF0LC_0LB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LG_1LB0RE_0LF0RC_0RB---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LC1LA_1RE0LF_---0RD_1RA1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RC1RA_1LE0RF_---0LD_1LA1RF_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_08 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LC1LA_1LE0LG_0LF0LE_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RC1RA_1RE0RG_0RF0RE_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_09 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RB_0RE0LD_0LF0RF_1RG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LB_0LE0RD_0RF0LF_1LG1RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1LE1LC_---0LF_1LA1LF_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1RE1RC_---0RF_1RA1RF_1RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_11 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD0RF_1LA0LE_1LD0RA_0RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD0LF_1RA0RE_1RD0LA_0LG1LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA---_1LA0LB_0RG1RF_0RA0RE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA---_1RA0RB_0LG1LF_0LA0LE_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_1LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_1RG1RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_14 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LD---_1LA0LE_0RC1LA_0RG0RE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RD---_1RA0RE_0LC1RA_0LG0LE_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_15 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_0LE0LE_1LC0LG_0LG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_0RE0RE_1RC0RG_0RG1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_16 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_0LG1LE_1RF0LA_0RB1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_0RG1RE_1LF0RA_0LB1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RD_1RE0LA_1RF1LE_0RB0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LD_1LE0RA_1LF1RE_0LB0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2758_18 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD1RB_1LE1LG_---1LF_1LA0LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD1LB_1RE1RG_---1RF_1RA0RF_1LF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_19 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RE1RD_1RC1RG_1LA0LF_1LB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_0LE1LD_1LC1LG_1RA0RF_1RB0RA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_20 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LD1LC_1RE1LE_0RF0LD_---1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0RD1RC_1LE1RE_0LF0RD_---1LA_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_21 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE0LB_0LA1LF_0LD0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RE0RB_0RA1RF_0RD0RD_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_22 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LE_1LC1RG_0RF0LC_1LD0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RE_1RC1LG_0LF0RC_1RD0LC_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_23 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_1LA1RA_0LF0LG_1LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_1RA1LA_0RF0RG_1RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2758_24 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LC_0LA0RG_0LB---_1LC0LB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1RC_0RA0LG_0RB---_1RC0RB_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
