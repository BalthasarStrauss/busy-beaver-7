(* CTL7D_6914.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6914) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_1RF0LC_1LA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_1LF0RC_1RA1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6914_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LF_0RE0LF_1LE1LC_1RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD0RF_0LE0RF_1RE1RC_1LA0RD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_02 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0RE_1LD1LA_---0RF_0RD0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD0LE_1RD1RA_---0LF_0LD0RD_1LG0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_03 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RE_1LD1LA_---0RF_0RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LB_1LD0LE_1RD1RA_---0LF_0LD0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_04 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_1RA0LB_1LG0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_1LA0RB_1RG0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6914_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1RE0LD_1LF0RE_0RA0LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1LE0RD_1RF0LE_0LA0RG_0RF1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0LA1LE_0RC0LF_0RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0RA1RE_0LC0RF_0LC0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_07 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD0LD_0RE1LC_1RG1LF_1RA1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_1RD0RD_0LE1RC_1LG1RF_1LA1RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_08 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE0LG_1LA0LB_1RC1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LA_0RE0RG_1RA0RB_1LC1LF_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_09 : ~halts (TM_from_str "1RB1RC_0RC1LB_1RD0RA_1LE1LA_0LF1LD_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_1LD0LA_1RE1RA_0RF1RD_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RF0RD_1LC1LE_1LB0RD_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LF0LD_1RC1RE_1RB0LD_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6914_11 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LF0LD_0LE0LD_1RF---_0RF1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1RF0RD_0RE0RD_1LF---_0LF1RG_1LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_12 : ~halts (TM_from_str "1RB1RC_1LC1RB_1LA1RD_1LF1LE_---0RA_1LG1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_1RA1LD_1RF1RE_---0LA_1RG1RF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6914_13 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LG0LD_0RD0RE_1LA---_0RC0RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RG0RD_0LD0LE_1RA---_0LC0LG_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6914_14 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RF_1RE---_1LB0LB_1RF0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD1LF_1LE---_1RB0RB_1LF0LG_0LA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_15 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1LD1LA_---0RF_0RD0LG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LE_1RD1RA_---0LF_0LD0RG_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_16 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LC0RD_---0RE_0RF0LF_1LF1LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RC0LD_---0LE_0LF0RF_1RF1RA_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_17 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_1LD1LA_---0RF_0RD0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LE_1RD1RA_---0LF_0LD0RC_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_18 : ~halts (TM_from_str "1RB1RC_1RC1RB_0LD1RE_0RG0LC_0RF0LA_0RD---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0RD1LE_0LG0RC_0LF0RA_0LD---_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_19 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LE0RD_1LB1RB_1LA1LG_1RC0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_1RE0LD_1RB1LB_1RA1RG_1LC0LF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6914_20 : ~halts (TM_from_str "1RB1RD_0RC---_1LC0LA_1RE0LG_0RD1RF_1LG1RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RC0RA_1LE0RG_0LD1LF_1RG1LC_1LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6914_21 : ~halts (TM_from_str "1RB1RD_1LC---_1LD0RA_1RE0LF_1LF0RD_0RG1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD0LA_1LE0RF_1RF0LD_0LG1RF_0LA1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6914_22 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RC1LA_0RG1RE_0RF0LB_1LG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LC1RA_0LG1LE_0LF0RB_1RG---_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6914_23 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RC1LA_0RG1RE_0RF0LB_1RD---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LC1RA_0LG1LE_0LF0RB_1LD---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6914_24 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RC1LA_0RG1RE_0RF0LB_1RD---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LC1RA_0LG1LE_0LF0RB_1LD---_0LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
