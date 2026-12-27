(* CTL7D_4432.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4432) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4432_00 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LE0LD_1RA1LC_1LG0LF_1RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RE0RD_1LA1RC_1RG0RF_1LC1LG_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_01 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LD0LB_0LE1RG_0RF---_0RF1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RD0RB_0RE1LG_0LF---_0LF1LA_0RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_02 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RA1LB_0LA1RE_0RD1RA_0LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0LA1RB_0RA1LE_0LD1LA_0RB1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA0LD_0RA1LE_0LF0LC_0LG---_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA0RD_0LA1RE_0RF0RC_0RG---_1LF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4432_04 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LD1LB_1RA1RD_1RA1LB_1LG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RF_1RD1RB_1LA1LD_1LA1RB_1RG1RC_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4432_05 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE1LD_0LB0LD_1RA0LF_1LC0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE1RD_0RB0RD_1LA0RF_1RC0LC_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_0LE0LC_1RA0RF_0RG0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_0RE0RC_1LA0LF_0LG0LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RD_0RE0LA_---0LF_0LG1LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD0LD_0LE0RA_---0RF_0RG1RG_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_08 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RG0LE_0LA1LE_1RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LG0RE_0RA1RE_1LG1RD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_09 : ~halts (TM_from_str "1RB1LC_1LB1LA_0RD1LD_0LG1RE_0RF0RE_1LD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RA_0LD1RD_0RG1LE_0LF0LE_1RD0RB_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_10 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0RG_0RE0LF_1LA---_0LA0LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0LG_0LE0RF_1RA---_0RA0RB_0LB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_11 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB0LC_---0LE_0LB0LF_1RB0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB0RC_---0RE_0RB0RF_1LB0RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RG_---1LE_1RF0LF_1LC0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RA0LG_---1RE_1LF0RF_1RC0RF_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_13 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD1LG_1LD0LE_0RE1LA_1RE0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD1RG_1RD0RE_0LE1RA_1LE0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_14 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RB0LC_1RB0RE_1RF0RD_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LB0RC_1LB0LE_1LF0LD_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_15 : ~halts (TM_from_str "1RB1RC_0LA1LF_0RD0RC_0LE1RG_1LE0LF_1LB---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RF_0LD0LC_0RE1LG_1RE0RF_1RB---_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_16 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LG0RD_1LE0LG_0LE1LF_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RG0LD_1RE0RG_0RE1RF_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_17 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD0RF_1RD0LB_0LA0LE_1RG---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD0LF_1LD0RB_0RA0RE_1LG---_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4432_18 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD0RG_0LE1LF_1LF---_0LA1LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD0LG_0RE1RF_1RF---_0RA1RD_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
