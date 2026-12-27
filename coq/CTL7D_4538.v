(* CTL7D_4538.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4538) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_00 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_0RF0LE_0LA1LE_0RG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_0LF0RE_0RA1RE_0LG0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4538_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LF_1LA0LB_0RF1RD_0RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RF_1RA0RB_0LF1LD_0LA1RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_02 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA1LA_1RE0LF_1LA0RB_1LD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA1RA_1LE0RF_1RA0LB_1RD1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_03 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RD_1RA0LE_1RB1LF_0LG1LE_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LD_1LA0RE_1LB1RF_0RG1RE_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1LE_1LA0RB_1LG1LF_0RG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1RE_1RA0LB_1RG1RF_0LG---_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD1RG_1LD0LE_1LF---_0LA1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_0LD1LG_1RD0RE_1RF---_0RA1RE_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_06 : ~halts (TM_from_str "1RB1LD_1LC0LD_1LG0RA_0LE1LG_1RF---_0RF0RB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RD_1RG0LA_0RE1RG_1LF---_0LF0LB_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4538_07 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RE_1LE0LG_1LF0LE_1RA0LE_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LE_1RE0RG_1RF0RE_1LA0RE_0LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LE_1LD0LE_1LC0RF_---0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA1RE_1RD0RE_1RC0LF_---0LG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RF_1LA1LG_0LA0LD_0LE0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LF_1RA1RG_0RA0RD_0RE0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_0LF1LE_1RF1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LD_1LG0RA_0RF1RE_1LF1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0RG_1LE1RD_1LA0LE_0RC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0LG_1RE1LD_1RA0RE_0LC1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4538_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LC0LD_1LE---_1RB0LE_1LA1RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RC0RD_1RE---_1LB0RE_1RA1LF_0RG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA1LD_0LE0LC_1RE0LF_1RB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA1RD_0RE0RC_1LE0RF_1LB0LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RF_1LE0LD_1LA1RF_---0RD_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0LF_1RE0RD_1RA1LF_---0LD_0LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_15 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RF_1RB0LE_0LA1LE_1RG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LF_1LB0RE_0RA1RE_1LG0RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_16 : ~halts (TM_from_str "1RB1RB_0RC1RA_0LD1RF_1LE1LG_0RA0LD_0RG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LA_0RD1LF_1RE1RG_0LA0RD_0LG---_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_17 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0LG_---1LE_1RF1LE_1RA0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_0RD0RG_---1RE_1LF1RE_1LA0LG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_18 : ~halts (TM_from_str "1RB1RC_0LC---_0RG0LD_1LE0LE_1RF1LD_1LD0RA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LG0RD_1RE0RE_1LF1RD_1RD0LA_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_19 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG1RD_0RB1LE_1RF0LF_1RG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG1LD_0LB1RE_1LF0RF_1LG0RE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_20 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_1LF0RA_0RE1RC_0LG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0RB_1RF0LA_0LE1LC_0RG1RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_21 : ~halts (TM_from_str "1RB1RE_0LC0LA_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RA_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_22 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LA1LC_---1RB_0RA1RF_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1RA1RC_---1LB_0LA1LF_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4538_23 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4538_24 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LF0LD_1LA---_0RE0RC_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RF0RD_1RA---_0LE0LC_0RF1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
