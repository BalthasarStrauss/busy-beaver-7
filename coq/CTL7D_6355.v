(* CTL7D_6355.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6355) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_00 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LC1RD_---1RE_1LF0LF_0RG1LE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RC1LD_---1LE_1RF0RF_0LG1RE_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_01 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LC0LA_1RE1LD_1RF1RB_0LD1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6355_02 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LE1LD_1LB0LG_0RA1LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RE1RD_1RB0RG_0LA1RF_1RA1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_03 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RA1LD_0LC0LE_0RF0LF_1RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1LA1RD_0RC0RE_0LF0RF_1LB0RG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RA_0RB1LE_0LF1RB_1LE0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LA_0LB1RE_0RF1LB_1RE0LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6355_05 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RA1LD_0LC1LC_1RG1RF_0LD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1LA1RD_0RC1RC_1LG1LF_0RD0LC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_1LA0RA_0RA0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE1RF_1RA0LA_0LA0RG_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6355_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1LE0RC_1RA1LF_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1RE0LC_1LA1RF_0LA0RG_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_08 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LC0LD_0LD1RA_0RF0RE_1RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RC0RD_0RD1LA_0LF0LE_1LG0RC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_09 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD---_1RE0RD_1LF0LG_0LF0RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD---_1LE0LD_1RF0RG_0RF0LA_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_10 : ~halts (TM_from_str "1RB0RF_0RC0RF_0RD1LF_1LE---_0LE1RA_1RG0RB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LF_0LD1RF_1RE---_0RE1LA_1LG0LB_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_11 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0RF_1LE1RA_1LB1LF_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0LF_1RE1LA_1RB1RF_1LG0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_12 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD0RA_1RE1LF_1RA0LC_0LE1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD0LA_1LE1RF_1LA0RC_0RE1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_13 : ~halts (TM_from_str "1RB0RG_0LC---_0RA0LD_1RE1RC_1RF0LF_1LF1LD_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0LA0RD_1LE1LC_1LF0RF_1RF1RD_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_14 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD---_0RE0LG_1LF1LA_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_0LD---_0LE0RG_1RF1RA_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_15 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_16 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_0LE---_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA0RD_0RE---_0LE1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_17 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_1RE0LB_---1LF_1RC0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_1LE0RB_---1RF_1LC0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_18 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF0LD_1LA---_1LD1RB_1RG0LG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RF0RD_1RA---_1RD1LB_1LG0RG_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6355_19 : ~halts (TM_from_str "1RB1LB_1RC0RB_0RD1LA_1LE0RF_0LD0RC_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0LD1RA_1RE0LF_0RD0LC_0RF1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_20 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0RD_1RC0RF_0RD0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE0LD_1LC0LF_0LD0RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_21 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RG_1LE1LA_1LF0RE_0LF1RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LG_1RE1RA_1RF0LE_0RF1LA_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_22 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0RD_0RG0LE_0LA0RF_1RC---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0LD_0LG0RE_0RA0LF_1LC---_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_23 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RF_0RA0LE_0LE1RA_0RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD0LF_0LA0RE_0RE1LA_0LG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6355_24 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD0LF_1LE0RB_1LC---_1LG1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD0RF_1RE0LB_1RC---_1RG1LF_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
