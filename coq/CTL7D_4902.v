(* CTL7D_4902.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4902) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1RE_1LF0LC_---0LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1LE_1RF0RC_---0RA_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_01 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RE_1LG1RE_1LF1LA_0RB0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LE_1RG1LE_1RF1RA_0LB0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RF_0LE1LD_1RB1LG_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LF_0RE1RD_1LB1RG_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LF_0LG1LE_1LC---_1LG0RB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RF_0RG1RE_1RC---_1RG0LB_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LC0LD_0LE0RB_1LA1RG_1RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RC0RD_0RE0LB_1RA1LG_1LA1LE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_1LA0LE_1LD1LD_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LA_1RA0RE_1RD1RD_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RC_1LA0LE_0LF0LD_0LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LC_1RA0RE_0RF0RD_0RG0LA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RC_1LA0LE_0LG0LD_0LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LC_1RA0RE_0RG0RD_0RG0LA_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LE0LE_1RA1LD_1RG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LA_1RE0RE_1LA1RD_1LG1RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1LF_1LA0LE_1LB1LD_0LG1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1RF_1RA0RE_1RB1RD_0RG1RG_---0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4902_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1LD_1LE1LF_1LA0RF_0LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1RD_1RE1RF_1RA0LF_0RA1RG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4902_11 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LA1RD_0RB1LF_1LF0LD_0LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1RA1LD_0LB1RF_1RF0RD_0RG0LE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_12 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RE0LD_1LC1LD_1RF1LA_0RG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1LE0RD_1RC1RD_1LF1RA_0LG---_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4902_13 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA1RD_0RB1LF_1LF0LD_0LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA1LD_0LB1RF_1RF0RD_0RG0LE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_14 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA0LF_1RD1LD_1RB1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA0RF_1LD1RD_1LB1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_15 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD1LC_0RB1LE_0LF1LE_0LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD1RC_0LB1RE_0RF1RE_0RD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_16 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RF1LD_1RE1LD_0LF1LE_0RB0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LF1RD_1LE1RD_0RF1RE_0LB0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_17 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LF_0RE1LD_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RF_0LE1RD_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_18 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA0RA_0RF0LA_1LG0LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA0LA_0LF0RA_1RG0RA_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RF_1LE1RE_1RD0LA_0RG0RB_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LF_1RE1LE_1LD0RA_0LG0LB_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_20 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RA_1RE0LF_1LF---_0LA1LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LA_1LE0RF_1RF---_0RA1RG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_21 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_1RA1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_22 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1RC0LC_1LF0LG_0LA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1LC0RC_1RF0RG_0RA1RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4902_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_1LE1RB_1RD1LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LA_1RE1LB_1LD1RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4902_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LC1RD_---1LA_1RF0LA_0LD0LG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RC1LD_---1RA_1LF0RA_0RD0RG_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
