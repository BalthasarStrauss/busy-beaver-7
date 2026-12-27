(* CTL7D_4428.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4428) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_00 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_01 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0LF---_1RC1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0RF---_1LC1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0RF---_1RG1LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0LF---_1LG1RB_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0RE_0RF1LC_0LD0LE_1RA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD0LE_0LF1RC_0RD0RE_1LA1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_04 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF---_0RB0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF---_0LB0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4428_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LB_1RE0LG_1RA0RF_1LC0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD1RB_1LE0RG_1LA0LF_1RC0LB_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4428_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE0LD_1RC0LG_0RF0RC_1LA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_1LE0RD_1LC0RG_0LF0LC_1RA1LB_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_07 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RE_1RG1LE_1LE0LA_1LA1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD0LE_1LG1RE_1RE0RA_1RA1LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4428_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0RG0RF_1LD1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LB_1RA0RC_0LG0LF_1RD1LB_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_09 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RG_1RF0LB_---1RD_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LG_1LF0RB_---1LD_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RG_---1LE_1RE0LF_1LC0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RA0LG_---1RE_1LE0RF_1RC0RF_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_0LG1LA_1LB0LD_1RE0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LF_0RG1RA_1RB0RD_1LE0LF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_0RD0RF_0LE1RA_1LA0LG_0RE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_0LD0LF_0RE1LA_1RA0RG_0LE0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1RD1RF_1LA1RE_0LB0LA_0RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1LD1LF_1RA1LE_0RB0RA_0LG0RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4428_14 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA1LD_0RD0LC_1LG1RF_---0RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA1RD_0LD0RC_1RG1LF_---0LE_1RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_15 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_0LF1LA_1RF1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LD_1LG0RA_0RF1RA_1LF1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_16 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LA0RF_1LF0LE_0RF1RB_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_1RA0LF_1RF0RE_0LF1LB_1RF0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_17 : ~halts (TM_from_str "1RB1LF_0LC1RD_0RE1LA_1RC1RG_1LD---_0RG0LF_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_0LE1RA_1LC1LG_1RD---_0LG0RF_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0LE_0LC1LA_1LE0LF_0LG1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD0RE_0RC1RA_1RE0RF_0RG1RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_19 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RF_0RB0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LF_0LB0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4428_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD1LC_1LA1LF_1RA0LB_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD1RC_1RA1RF_1LA0RB_1RD0RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4428_21 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LB_---1RE_1LF0RA_1LC1LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RB_---1LE_1RF0LA_1RC1RF_0LC1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
