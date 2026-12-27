(* CTL7D_4913.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4913) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4913_00 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD1RC_1LB1LE_1RF0LD_---1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LE_1RD1LC_1RB1RE_1LF0RD_---1LG_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4913_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RF_0LE---_0LG1LF_1RA0LF_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1LF_0RE---_0RG1RF_1LA0RF_0LF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_02 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE1LD_1LB0LG_0RF0LC_0RE1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE1RD_1RB0RG_0LF0RC_0LE1LA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_03 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE1LD_1LB0LG_0RF0LC_0RF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE1RD_1RB0RG_0LF0RC_0LF1LA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_04 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE1LD_1LB1LG_0RF0LC_0RE1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE1RD_1RB1RG_0LF0RC_0LE1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE1LD_1LB1LG_0RF0LC_0RF1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE1RD_1RB1RG_0LF0RC_0LF1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_06 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RD0LD_1LB1RE_0LG1RF_1RA---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0LD0RD_1RB1LE_0RG1LF_1LA---_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_07 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LD1RA_1RE0LB_---0RF_1LB1RF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1RD1LA_1LE0RB_---0LF_1RB1LF_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4913_08 : ~halts (TM_from_str "1RB0RB_1LC0RD_---1LD_1RE1LG_0RE1RF_1RA0LC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_---1RD_1LE1RG_0LE1LF_1LA0RC_0RD1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF1LD_0LE0LC_1LB---_1RF1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF1RD_0RE0RC_1RB---_1LF1LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4913_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0RE1LF_1LA0LE_0LG0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0LE1RF_1RA0RE_0RG0LB_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_11 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_0RB1RF_0LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_0LB1LF_0RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LE0LD_1LE1LD_0RA0LG_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RE0RD_1RE1RD_0LA0RG_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LB_1LE0RG_1LF1LC_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RB_1RE0LG_1RF1RC_0LA0RG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_14 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD0LC_1LE0LA_1RF---_1LA1RE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD0RC_1RE0RA_1LF---_1RA1LE_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_15 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LE1LD_1LE---_1LF1LC_1LA1LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RE1RD_1RE---_1RF1RC_1RA1RG_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_16 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RB_1RE---_1LF1LA_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_1LD0LB_1LE---_1RF1RA_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_17 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD0RG_1LE1RA_1LF0LE_1LB1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD0LG_1RE1LA_1RF0RE_1RB1RF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_18 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD1RA_1LE0LD_1RA1LF_0LG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD1LA_1RE0RD_1LA1RF_0RG0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_19 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LA1RG_0LE1LD_1RF1LE_0RC1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RA1LG_0RE1RD_1LF1RE_0LC1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_20 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RA_1LC0LE_0LF---_0LG1LF_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0LA_1RC0RE_0RF---_0RG1RF_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_21 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0LF_1LB1RA_---1LF_1LG1LC_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0RF_1RB1LA_---1RF_1RG1RC_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_22 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LC0RE_0LG1RF_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0RD_0RC0LE_0RG1LF_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_23 : ~halts (TM_from_str "1RB0RB_1RC1LE_0LD1RG_1LE1LD_1RA1LF_---0LB_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0RD1LG_1RE1RD_1LA1RF_---0RB_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4913_24 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RB_---1LA_0LF1LC_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LB_---1RA_0RF1RC_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
