(* CTL7D_3236.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3236) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB1RF_1LD0LE_1RA0LA_---1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB1LF_1RD0RE_1LA0RA_---1LG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_01 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RA_---1LE_1RD0LF_1LB1LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LA_---1RE_1LD0RF_1RB1RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_02 : ~halts (TM_from_str "1RB1LA_1RC1LB_1RD1RF_1LE1RG_1LA0LE_---0RG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1LD1LF_1RE1LG_1RA0RE_---0LG_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_03 : ~halts (TM_from_str "1RB1LA_1RC1LC_1RD0RE_1LA1LG_1RG0LF_1LE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_1LD0LE_1RA1RG_1LG0RF_1RE1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3236_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RB_1LD0RE_1RG1LF_0LA0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LB_1RD0LE_1LG1RF_0RA0LE_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_05 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LA_1RE1RB_0LA0RD_---0LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RA_1LE1LB_0RA0LD_---0RG_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RA_1LB0LE_0LG0LD_0LC1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0LA_1RB0RE_0RG0RD_0RC1RE_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_07 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RD0LC_0LE1LE_1RF---_1RG0RC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LD0RC_0RE1RE_1LF---_1LG0LC_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_08 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD0LA_1LE1LB_1LF1LG_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_0LD0RA_1RE1RB_1RF1RG_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_09 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD1LC_1LE0LA_1LF1LG_1LB1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_0LD1RC_1RE0RA_1RF1RG_1RB1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_10 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LD1RF_1RC1LE_1LD0LD_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RD1LF_1LC1RE_1RD0RD_0LG1LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_11 : ~halts (TM_from_str "1RB1LB_0RC0RD_0LC1LD_1RE0LE_1RG1LF_---0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LD_0RC1RD_1LE0RE_1LG1RF_---0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_12 : ~halts (TM_from_str "1RB1LB_1LC0LG_---0LD_1RE0LA_0RF1RD_1LF1RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_---0RD_1LE0RA_0LF1LD_1RF1LE_1RG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_13 : ~halts (TM_from_str "1RB1LB_1LC0RB_0RG0LD_1LE1LG_1LF---_1RA0LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LB_0LG0RD_1RE1RG_1RF---_1LA0RC_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_14 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD0LB_0RE---_0RB1RF_1RB0RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD0RB_0LE---_0LB1LF_1LB0LG_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_15 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LF1LD_1LA1LE_---0LC_1RG0LC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_0RF1RD_1RA1RE_---0RC_1LG0RC_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_16 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0RG_1LD1RE_---1LA_1RD0LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD0LG_1RD1LE_---1RA_1LD0RG_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_17 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3236_18 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LE_1RF1LE_1RF0LD_0RA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0RE_1LF1RE_1LF0RD_0LA1LD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_19 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RG_1RA1LE_1LA1RE_---0LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0LG_1LA1RE_1RA1LE_---0RA_1LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_20 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_21 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RD0LF_1LA1RE_1RC0RG_1LA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1LD0RF_1RA1LE_1LC0LG_1RA0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_22 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1RF_1LE0RE_1LF0RC_1RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA1LF_1RE0LE_1RF0LC_1LE1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3236_23 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LB_0LE1RF_1LF1RG_1LA---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RB_0RE1LF_1RF1LG_1RA---_1LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3236_24 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LC_1RB1RE_1LC---_1RG0LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RC_1LB1LE_1RC---_1LG0RD_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
