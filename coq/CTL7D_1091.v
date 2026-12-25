(* CTL7D_1091.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1091) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_---0LD_0RE1LD_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---0RD_0LE1RD_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_01 : ~halts (TM_from_str "1RB0LG_0LC1LD_0RD1LD_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_0LD1RD_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RG_0RE1RA_1LF1RD_0LB0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LG_0LE1LA_1RF1LD_0RB0RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_03 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD0RF_1LE0LF_0LA1LD_0RD1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1LD0LF_1RE0RF_0RA1RD_0LD1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1091_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LF_1RE0RA_1LC0LA_1LC1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RF_1LE0LA_1RC0RA_1RC1LE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_05 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1LF1LD_0LA1LB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1RF1RD_0RA1RB_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_06 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RA_0LE0LD_1LF1LE_---0LA_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1LA_0RE0RD_1RF1RE_---0RA_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_07 : ~halts (TM_from_str "1RB0LG_1LB0RC_0LE0LD_1LE1RF_0RD0LC_0RG---_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_0RE0RD_1RE1LF_0LD0RC_0LG---_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_08 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_0RB0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_0LB0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1091_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0RB_1LE1LA_0RC---_1LA1LF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LF0LB_1RE1RA_0LC---_1RA1RF_1RC0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1RB1LC_1RB1RD_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1LB1RC_1LB1LD_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1LE0LG_1LA0LG_0RC0RG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_1RE0RG_1RA0RG_0LC0LG_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE0LA_1RA1LB_1RA1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_0RE0RA_1LA1RB_1LA1LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1091_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RE0LD_0LB1LD_1LF0RF_0RF1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LE0RD_0RB1RD_1RF0LF_0LF1LC_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_14 : ~halts (TM_from_str "1RB0LG_1LC1LE_0RF0RD_1LE1RE_1LF1RC_---0LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0LF0LD_1RE1LE_1RF1LC_---0RG_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_15 : ~halts (TM_from_str "1RB0LG_1LC1LE_0RF1RD_1LD0RE_0LC1RC_1LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0LF1LD_1RD0LE_0RC1LC_1RG---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_16 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LD1LC_1RE0LA_0LF---_1LC1RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0RD1RC_1LE0RA_0RF---_1RC1LA_0RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_17 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_1LE0LA_1RF0LD_1RA1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_1RE0RA_1LF0RD_1LA1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_18 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1LE1LA_0RB0RG_1RA1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1RE1RA_0LB0LG_1LA1LE_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_19 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_0RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_20 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RG_0LE0RF_1LC1LE_0LA1RF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LG_0RE0LF_1RC1RE_0RA1LF_1RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_21 : ~halts (TM_from_str "1RB0LG_1RC0LC_0LC1RD_0RE---_1LF0RF_0LG0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_0RC1LD_0LE---_1RF0LF_0RG0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1091_22 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD1RG_0LE0RF_0RA1RF_1LB0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD1LG_0RE0LF_0LA1LF_1RB0RB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_---0LE_0LF1RF_1LA0LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_---0RE_0RF1LF_1RA0RF_1RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1091_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RA_1RE1LD_0RF0LC_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LA_1LE1RD_0LF0RC_0RG---_1RA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
