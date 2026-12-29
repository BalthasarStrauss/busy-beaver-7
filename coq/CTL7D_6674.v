(* CTL7D_6674.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6674) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6674_00 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD0RF_1RA0LA_---0LF_1LG0RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD0LF_1LA0RA_---0RF_1RG0LC_1LC0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_01 : ~halts (TM_from_str "1RB1LE_1LC0LF_1LD0RD_---1RE_1LA0LG_0RA1RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1RD0LD_---1LE_1RA0RG_0LA1LG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_02 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA0RA_1RG0LC_1LC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA0LA_1LG0RC_1RC0LE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0LC_1LC0RE_0LE0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0RC_1RC0LE_0RE0RE_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0LE_---1LC_1LF0LF_0LA0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0RE_---1RC_1RF0RF_0RA0LG_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_05 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD---_1LE0LE_1RA0LA_1RG0LE_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD---_1RE0RE_1LA0RA_1LG0RE_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_06 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_07 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_0RE0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_08 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD---_1RE1RD_0LF0RA_0RE1LF_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1LD---_1LE1LD_0RF0LA_0LE1RF_0RD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LA1LD_0RF1RB_1LG1LD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RA1RD_0LF1LB_1RG1RD_0RD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0LE0LC_0RB0LG_0RB1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0RE0RC_0LB0RG_0LB1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RA1LD_1LE1LF_1LA---_1LC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0LA1RD_1RE1RF_1RA---_1RC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE1LG_0LC0RC_0RA1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE1RG_0RC0LC_0LA1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_13 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LC0RD_0RA1LE_0LF---_0LD0LB_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RC0LD_0LA1RE_0RF---_0RD0RB_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_1RC0LE_1RB0LD_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LF_1LC0RE_1LB0RD_1LG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_15 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_1RA1LB_1LA0RD_1LE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_1LA1RB_1RA0LD_1RE0LG_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_16 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_1RA1LB_1LA0RD_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_1LA1RB_1RA0LD_1RE0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_17 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_0RB1LE_0LD0LB_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_0LB1RE_0RD0RB_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6674_18 : ~halts (TM_from_str "1RB1RC_1RC0LD_1RD0LF_1RE1LD_1LC1RG_---1LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1LD0RF_1LE1RD_1RC1LG_---1RB_0LA0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_19 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RA1LC_1RA1RE_---0LF_0RA1LG_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_1LA1RC_1LA1LE_---0RF_0LA1RG_0LG1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_20 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RF0RA_1RE---_0RB0RF_1RG0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LF0LA_1LE---_0LB0LF_1LG0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6674_21 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE---_0RG0LC_0LE1RE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_0LE---_0LG0RC_0RE1LE_0LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6674_22 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0RA_1LE1RG_1RB0LF_0LD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0LE0LA_1RE1LG_1LB0RF_0RD0RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6674_23 : ~halts (TM_from_str "1RB1RD_1LC1RF_---0RA_1LE0LE_1LA1LE_1RG0LC_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_---0LA_1RE0RE_1RA1RE_1LG0RC_0RD0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6674_24 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD1LB_1RA---_0RF0LC_1LG0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD1RB_1LA---_0LF0RC_1RG0LD_1RA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
