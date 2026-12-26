(* CTL7D_2303.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2303) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2303_00 : ~halts (TM_from_str "1RB1LG_1LC1LC_1RD1LB_---0RE_1RG1LF_1RA0RC_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_1LD1RB_---0LE_1LG1RF_1LA0LC_0LF0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_01 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD0LD_0RE0RD_0LF0RC_1LA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1LD0RD_0LE0LD_0RF0LC_1RA0RB_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2303_02 : ~halts (TM_from_str "1RB1LG_1LC1RC_0RF1LD_1LE0LA_1LC0LG_---1RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_0LF1RD_1RE0RA_1RC0RG_---1LG_1RE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_03 : ~halts (TM_from_str "1RB1LG_1LC1RC_0RF1LD_1RB0LE_0LA1LA_---1RB_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_0LF1RD_1LB0RE_0RA1RA_---1LB_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RD1LB_---0RF_1LC1RG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1LD1RB_---0LF_1RC1LG_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_05 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LF1LD_0LE1LB_1RF0LG_1RA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RF1RD_0RE1RB_1LF0RG_1LA0RC_---0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2303_06 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD1LB_1LD1RE_1LF0RF_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LD1RB_1RD1LE_1RF0LF_1LA1LD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_07 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_1RE0RC_1LF1RB_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RG_1LE0LC_1RF1LB_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_08 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD0RF_1LE1LD_0LA0RC_0RB1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD0LF_1RE1RD_0RA0LC_0LB1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_09 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LC0LD_1RA0LE_0LF0LB_1LD0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RC0RD_1LA0RE_0RF0RB_1RD0RD_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_10 : ~halts (TM_from_str "1RB1LG_1RC1LD_1RD0RA_0LE0RG_---1LF_0LB0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1LD0LA_0RE0LG_---1RF_0RB0LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_11 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LG_---1RE_1LF1LE_0RG0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RG_---1LE_1RF1RE_0LG0RC_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_12 : ~halts (TM_from_str "1RB1LG_1RC1RD_1RD0LE_1LE0RB_0RA1LF_1LC1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1LD0RE_1RE0LB_0LA1RF_1RC1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_1RF0RC_1LE1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_1LF0LC_1RE1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_14 : ~halts (TM_from_str "1RB1RA_0LC0RF_---0LD_1RA1LE_0LF0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_---0RD_1LA1RE_0RF0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2303_15 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RF1LD_1LE1LC_0LC1LE_0RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1LF1RD_1RE1RC_0RC1RE_0LG0RE_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_16 : ~halts (TM_from_str "1RB1RA_0RC0LB_1LD0RF_1LE---_0LA0LF_0RC1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1RD0LF_1RE---_0RA0RF_0LC1RG_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_17 : ~halts (TM_from_str "1RB1RA_0RC0LD_1RD0LE_1LE0RF_1LC0LC_1RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1LD0RE_1RE0LF_1RC0RC_1LA1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_18 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD---_0RE0RA_1LF1LE_0LG1LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD---_0LE0LA_1RF1RE_0RG1RF_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_19 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LA_1LE1LD_0RA0LD_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RA_1RE1RD_0LA0RD_1LG1LE_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_20 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RF_1LE0LE_1RB1LD_1RG---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LF_1RE0RE_1LB1RD_1LG---_0LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_21 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_22 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0RF_1LE1LE_1RG1LF_1LE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0LF_1RE1RE_1LG1RF_1RE0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_23 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RD1LF_1RC1RE_---1LA_1LC0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LD1RF_1LC1LE_---1RA_1RC0RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2303_24 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1RA0RE_0RD0LB_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1LA0LE_0LD0RB_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
