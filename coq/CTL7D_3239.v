(* CTL7D_3239.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3239) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1LD_1LE0LD_1RF0LB_---1RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1RD_1RE0RD_1LF0RB_---1LE_1LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3239_01 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RF0RD_1RG0LE_1RF1LB_1RD---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0LF0LD_1LG0RE_1LF1RB_1LD---_1RD1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_0LG0LC_1RF1LE_0RB1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_0RG0RC_1LF1RE_0LB1LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_0LG0LC_1LF0RB_0RD0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_0RG0RC_1RF0LB_0LD0RF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_04 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE0LD_0LE1LA_0RF0LG_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LE0RD_0RE1RA_0LF0RG_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RB0LD_1RA0LA_1RF0RG_1RC0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LB0RD_1LA0RA_1LF0LG_1LC0LB_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RC1LD_1LA0LC_0RG0RF_1LF1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LC1RD_1RA0RC_0LG0LF_1RF1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RA_0LE1LD_1RF0LF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LA_0RE1RD_1LF0RF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3239_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LF0RD_1RB1LE_0LC0LA_1LA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RF0LD_1LB1RE_0RC0RA_1RA0RG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA0RA_0LE1LD_1RF0LF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA0LA_0RE1RD_1LF0RF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_10 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA0RD_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA0LD_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_11 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RE0LD_1LB1LE_1RA0RF_1LD0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LE0RD_1RB1RE_1LA0LF_1RD0LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1LG_1LC0LD_1RE0RF_0RB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1RG_1RC0RD_1LE0LF_0LB0LB_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3239_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RD_0LG0LC_1RE1RF_1LB0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LD_0RG0RC_1LE1LF_1RB0LB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0LC_1RE---_0LF0RG_0LB1LB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0RC_1LE---_0RF0LG_0RB1RB_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_15 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD---_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD---_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_16 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0LF_1LA1LE_0LC1LC_0RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0RF_1RA1RE_0RC1RC_0LA1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_17 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0LA_1RE1LA_0RC1RF_0RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA0RA_1LE1RA_0LC1LF_0LG1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD1RF_1LE0LA_1RA0LD_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD1LF_1RE0RA_1LA0RD_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA1LG_---0LE_1RF0LF_0RG1LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RA1RG_---0RE_1LF0RF_0LG1RD_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_20 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG0RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3239_21 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LC1LB_1LA0RC_0LG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA1LE_0RC1RB_1RA0LC_0RG0RC_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_22 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA1RF_1LA0LE_1LD0RA_1LF1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_0RA1LF_1RA0RE_1RD0LA_1RF1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_23 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD1RF_1LA0LE_1LD0RA_0RG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD1LF_1RA0RE_1RD0LA_0LG0LA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3239_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0LF1LE_1LD0LG_0RC---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_0RF1RE_1RD0RG_0LC---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
