(* CTL7D_6800.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6800) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RG_0RE1LE_0LF1RC_---1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LG_0LE1RE_0RF1LC_---1RB_0RA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RE_1RC0LA_1RF0RA_1LB---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LE_1LC0RA_1LF0LA_1RB---_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_02 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD---_1LA0RE_1RF0LA_1RD0LF_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD---_1RA0LE_1LF0RA_1LD0RF_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_03 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0RG_1LE0RG_0LF1LE_---1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0LG_1RE0LG_0RF1RE_---1RB_0RA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_04 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RF_0LE1LG_1RB1LA_0RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LF_0RE1RG_1LB1RA_0LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_05 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RF_0LE1RE_1RB1LA_0RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LF_0RE1LE_1LB1RA_0LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1LC1RE_1RF---_0RG0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1RC1LE_1LF---_0LG0LA_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6800_07 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD0LA_1RE0RC_1LF0RA_---0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1LD0RA_1LE0LC_1RF0LA_---0RG_0RF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6800_08 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1LC_1RE0RC_1LF0RA_---0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1LD1RC_1LE0LC_1RF0LA_---0RG_0RF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0RD_1LE1LB_1RB0RF_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD0LD_1RE1RB_1LB0LF_1LG0LA_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RE1LF_1RG1RF_0LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LE1RF_1LG1LF_0RA0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6800_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE1LB_0RA1LF_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE1RB_0LA1RF_1LG0RE_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6800_12 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LD0LC_1RE0LD_0RG0RF_0LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_1RD0RC_1LE0RD_0LG0LF_0RG---_1LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_13 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0RD_1LC1LE_1LF1LD_0RE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG0LD_1RC1RE_1RF1RD_0LE0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA0LD_1RA1LF_1RC0RG_0RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA0RD_1LA1RF_1LC0LG_0LA0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_15 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_1RE1LG_1RA1RA_0RD1LC_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_1LE1RG_1LA1LA_0LD1RC_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_16 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC1LG_1RF0RF_0RA---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC1RG_1LF0LF_0LA---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_17 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC1RG_0RB0RF_0RA1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC1LG_0LB0LF_0LA1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_18 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC0LB_1LF0RG_0RB1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC0RB_1RF0LG_0LB1LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_19 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0LD_0LE0LB_0LC0LA_1RF0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF0RD_0RE0RB_0RC0RA_1LF0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_20 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LB0RF_0LA1LA_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LG_1RB0LF_0RA1RA_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6800_21 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RB_1LE0RC_0LF0LD_1LG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LB_1RE0LC_0RF0RD_1RG1RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_22 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RG_1LA1LE_---0LF_0RD0LB_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LG_1RA1RE_---0RF_0LD0RB_1LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_23 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0RC_0RE0RA_1LF---_1LB0LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD0LC_0LE0LA_1RF---_1RB0RA_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6800_24 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1LC0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1RC0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
