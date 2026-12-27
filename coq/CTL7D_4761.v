(* CTL7D_4761.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4761) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_00 : ~halts (TM_from_str "1RB0RE_0LC---_1LF0RD_1LE0RC_0LC0LG_1RD0LF_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RF0LD_1RE0LC_0RC0RG_1LD0RF_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4761_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1LD_0RF0LB_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0RD1RC_1LE1RD_0LF0RB_1LA0RD_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LA1LD_1LE---_1LF0LD_0RF0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RA1RD_1RE---_1RF0RD_0LF0RC_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_03 : ~halts (TM_from_str "1RB0RE_0LC1RE_0LG1LD_1LE1LF_1RA0LD_0LF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0RG1RD_1RE1RF_1LA0RD_0RF0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_04 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD1RA_0LA1RE_1LF0RG_0LG---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_0RD1LA_0RA1LE_1RF0LG_0RG---_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_05 : ~halts (TM_from_str "1RB0RE_0RC1RF_1RD1LD_1LA1RB_1LC1RE_---1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1LD1RD_1RA1LB_1RC1LE_---1RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_06 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD---_0LA1RD_1LF1RE_1LA0LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD---_0RA1LD_1RF1LE_1RA0RF_0LD0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4761_07 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LG0RD_1RA1LE_0LF---_1RD0LC_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RG0LD_1LA1RE_0RF---_1LD0RC_0RF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_08 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RA1LD_1RC1LB_0LF0RF_0LG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LA1RD_1LC1RB_0RF0LF_0RG1LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4761_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD1LB_1LE1LC_1RA0RF_---1RE_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RD1RB_1RE1RC_1LA0LF_---1LE_1LG0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0LE1LF_1RA0LD_0LC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_0RE1RF_1LA0RD_0RC1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF0LE_1RA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF0RE_1LA1LG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF1RA_1RA1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF1LA_1LA1LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_1RF1RA_1LA0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_1LF1LA_1RA0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA1LC_1LB1RA_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RB_1LA1RC_1RB1LA_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_15 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA1LC_1LB1RA_1LG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RB_1LA1RC_1RB1LA_1RG1RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC0LG_1RC0LF_0RC0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC0RG_1LC0RF_0LC0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_17 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LD_1LE0LC_1RA0LD_1RG1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RD_1RE0RC_1LA0RD_1LG1LD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_18 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RG_1RE1LC_---0RF_1LG1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LG_1LE1RC_---0LF_1RG1LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_19 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE0LA_1RD1RC_1RG0LG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1RE0RA_1LD1LC_1LG0RG_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_20 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LG1LD_1LE---_1LA0LB_0RE1LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_0RG1RD_1RE---_1RA0RB_0LE1RE_1RE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_21 : ~halts (TM_from_str "1RB0RF_0LC1LD_0RA1LB_1LF1RE_1LC0RD_1RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_0LA1RB_1RF1LE_1RC0LD_1LG1RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_22 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG1RD_1LE---_1LF0LF_1RA0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG1LD_1RE---_1RF0RF_1LA0RE_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_23 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD1RA_1LE0LA_1LA0RB_1LD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_0LD1LA_1RE0RA_1RA0LB_1RD0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4761_24 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RB_0LD1LE_1LF0LA_1RD1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD0LB_0RD1RE_1RF0RA_1LD1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
