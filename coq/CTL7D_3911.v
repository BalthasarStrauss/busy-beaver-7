(* CTL7D_3911.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3911) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_00 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD0RG_0RE---_1LF1RG_1LF1LA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD0LG_0LE---_1RF1LG_1RF1RA_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3911_01 : ~halts (TM_from_str "1RB0LG_1RC0LG_1RD0RB_0RE1RA_1LF---_1LG0LB_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1LD0LB_0LE1LA_1RF---_1RG0RB_1RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RC_1LG1LE_---0RF_1LF0LD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LC_1RG1RE_---0LF_1RF0RD_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_0RA0LE_0LD1LE_0LG---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_0LA0RE_0RD1RE_0RG---_0RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1RE_1LE1LD_0LF0LD_1LA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD1LE_1RE1RD_0RF0RD_1RA0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_05 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1RA_1LA1LD_0LA0LF_1LE1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD1LA_1RA1RD_0RA0RF_1RE1RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3911_06 : ~halts (TM_from_str "1RB0LG_1RC1LF_0LD0RE_---1LE_1RB0LB_1RC0LA_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0RD0LE_---1RE_1LB0RB_1LC0RA_1RF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_08 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0LG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0RG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_09 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RB_0RE0LE_0LF1RA_1LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LB_0LE0RE_0RF1LA_1RA1RF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_11 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA1LE_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA1RE_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_12 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1LC1RA_---0LB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1RC1LA_---0RB_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_13 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RF0LD_0LE0RG_1RF---_1RA0LB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LF0RD_0RE0LG_1LF---_1LA0RB_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_14 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LF1LD_0LE0LA_1RA0LC_---1LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0RF1RD_0RE0RA_1LA0RC_---1RG_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_15 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1LF_1LE1RA_1RD0LB_1LF0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1RF_1RE1LA_1LD0RB_1RF0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE0RC_0LC1LC_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE0LC_0RC1RC_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_17 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LD0LC_1RA0LE_1LF0LC_0LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1RD0RC_1LA0RE_1RF0RC_0RC0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RC0LD_1LE---_1LF1LB_1RG0LE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0LC0RD_1RE---_1RF1RB_1LG0RE_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3911_19 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RC1LA_0LG0LE_0LF0LA_0LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LC1RA_0RG0RE_0RF0RA_0RC1RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_0RE0RB_0LE1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_0LE0LB_0RE1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LB0LF_0LG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RB0RF_0RG0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_22 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1LA1LG_1LC1LF_1RG1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1RA1RG_1RC1RF_1LG1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_1LE0LB_0RD---_0LG1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF1RD_1RE0RB_0LD---_0RG1LF_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3911_24 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD0LD_1LE1LC_1RF0RA_1RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD0RD_1RE1RC_1LF0LA_1LA1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
