(* CTL7D_5030.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5030) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LE_1LC1RD_1LC0LC_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA1RE_1RC1LD_1RC0RC_0LG0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_01 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RB_1LD0LE_1LA0LF_1RD0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0LB_1RD0RE_1RA0RF_1LD0RE_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_02 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RG_1RA1LC_1LF1RA_0LF1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LG_1LA1RC_1RF1LA_0RF1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_03 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE1RC_1RF0LC_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE1LC_1LF0RC_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1LB_1LE---_0LF0LD_1LA0RD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LD1RB_1RE---_0RF0RD_1RA0LD_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_05 : ~halts (TM_from_str "1RB0RE_0LC1LC_1RD1LB_1RA1LG_0LF1RE_1LD0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1LD1RB_1LA1RG_0RF1LE_1RD0LF_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LC1RD_---1LE_0LF0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RC1LD_---1RE_0RF0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_07 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD0LA_0LE0RA_1LF1RE_1RF0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD0RA_0RE0LA_1RF1LE_1LF0RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_08 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1RC_1LE0LA_1RB1LF_0LC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1LC_1RE0RA_1LB1RF_0RC1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_09 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1RC_1LE0LA_1RB1LF_0RF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_0RD1LC_1RE0RA_1LB1RF_0LF1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_10 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LF_1LA0LD_---1LF_0LC1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RF_1RA0RD_---1RF_0RC1LG_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_11 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD1RA_1LC1RA_1LF0LB_0LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD1LA_1RC1LA_1RF0RB_0RB0RE_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_12 : ~halts (TM_from_str "1RB0RE_1LC---_1LG0LD_1LE1LC_1RF0LE_1RA0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RG0RD_1RE1RC_1LF0RE_1LA0LC_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_13 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0RD_1LE1RD_0LC1LF_1RG0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LA0LD_1RE1LD_0RC1RF_1LG0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5030_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE0LD_1LB0RG_1LB1RF_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE0RD_1RB0LG_1RB1LF_0LE1LG_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5030_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1LD_0LB0RG_1LB1RF_1RG---_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1RD_0RB0LG_1RB1LF_1LG---_0RA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_16 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB0RC_0LG0RF_---1RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB0LC_0RG0LF_---1LA_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_17 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB0RC_0LG1RF_---0LD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB0LC_0RG1LF_---0RD_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_18 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB0RG_0LG0RF_---1RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB0LG_0RG0LF_---1LA_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_19 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1LB1LB_0LG0RF_---1RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1RB1RB_0RG0LF_---1LA_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_20 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1RC1LB_0LG0RF_---1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1LC1RB_0RG0LF_---1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_21 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LF1LD_0RE1LG_1LC1RA_0LA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RF1RD_0LE1RG_1RC1LA_0RA0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_22 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA1LD_1LC0LF_1RC1RA_---1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA1RD_1RC0RF_1LC1LA_---1RG_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5030_23 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LC_1RF---_0RG1LF_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB0RC_1LF---_0LG1RF_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5030_24 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0LE0LG_1RF0LC_0RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0RE0RG_1LF0RC_0LA0RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
