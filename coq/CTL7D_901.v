(* CTL7D_901.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 901) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_00 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD0LF_1LE0RG_0LB0LC_---1LC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD0RF_1RE0LG_0RB0RC_---1RC_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_01 : ~halts (TM_from_str "1RB0LA_1RC1LC_1RD0RF_1LE0RG_1LB1LE_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1LD0LF_1RE0LG_1RB1RE_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_02 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD0RE_0RA1LA_1RA---_1RG1RF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0RD0LE_0LA1RA_1LA---_1LG1LF_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_901_03 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RF_1LE0LE_0LF1LC_1RA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LF_1RE0RE_0RF1RC_1LA0LC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_04 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1LE0RF_1RA1LF_1RA0RG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1RE0LF_1LA1RF_1LA0LG_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_05 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1LE1RG_1RA0LF_1RB0LE_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1RE1LG_1LA0RF_1LB0RE_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1LD_1LE1LA_0LF0RF_0RA1LD_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---1RD_1RE1RA_0RF0LF_0LA1RD_0RE1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1RD_0LE1LD_0RA0LF_1LD0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---1LD_0RE1RD_0LA0RF_1RD0RG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_08 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LD1LC_0RB0LA_0RF1RE_1LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1RD1RC_0LB0RA_0LF1LE_1RC1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_09 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0RD_1RE1RC_1LF0LA_1LG0LE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_0LD0LD_1LE1LC_1RF0RA_1RG0RE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_10 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RF_0LE1LF_1RC1RC_0LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LF_0RE1RF_1LC1LC_0RA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_901_11 : ~halts (TM_from_str "1RB0LB_0RC1RD_1RD---_1LE1RG_0LA1LF_1LG0LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1LD---_1RE1LG_0RA1RF_1RG0RA_0LD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_901_12 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0RE_0LA0LD_1RB1RG_1LD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0LE_0RA0RD_1LB1LG_1RD1LB_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0RA_0RE0LA_1RC1RF_0LC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0LA_0LE0RA_1LC1LF_0RC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LE1RA_1LB1RE_1RF0RG_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RE1LA_1RB1LE_1LF0LG_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LC_0LE0LA_1RF0RA_1RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RC_0RE0RA_1LF0LA_1LA1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_16 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD0LC_0RE1LB_1RE1RC_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0RD0RC_0LE1RB_1LE1LC_0LA1LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_901_17 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0RD_0RF1LE_0LD0LA_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0LD_0LF1RE_0RD0RA_0LA1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_18 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LA1RE_1RG1RF_0RD1RD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RA_0RA1LE_1LG1LF_0LD1LD_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_19 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LC_0RE0RG_---1RF_1RA0RE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RC_0LE0LG_---1LF_1LA0LE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_20 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LA0RD_1LE1RD_0LC1LF_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_1RA0LD_1RE1LD_0RC1RF_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_21 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1LB0RC_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1RB0LC_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_22 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LC0RD_1RA0LE_1RF0LD_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RC0LD_1LA0RE_1LF0RD_1LG---_1RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_23 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_901_24 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
