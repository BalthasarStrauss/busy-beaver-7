(* CTL7D_769.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 769) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_00 : ~halts (TM_from_str "1RB0RG_1LC0LD_---1LA_0LA1RE_0RF1LC_1LD1RE_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---1RA_0RA1LE_0LF1RC_1RD1LE_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_01 : ~halts (TM_from_str "1RB0RG_1LC0LD_---1LD_1LE1LB_0LF0LE_1RG1RD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---1RD_1RE1RB_0RF0RE_1LG1LD_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_02 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LD0LC_1LE0RB_1RF0LB_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RD0RC_1RE0LB_1LF0RB_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_769_03 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LE1LD_1LB1RE_0RF0RD_1RG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RE1RD_1RB1LE_0LF0LD_1LG0LD_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RE0LD_0LB1LF_1RE1RA_1RF0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0LE0RD_0RB1RF_1LE1LA_1LF0LC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_05 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LA1LB_---0LE_0LF0RA_1RF0LA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1RA1RB_---0RE_0RF0LA_1LF0RA_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LD0LC_0LE1RC_0RF0LB_1RA---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1RD0RC_0RE1LC_0LF0RB_1LA---_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_07 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LE1LD_0LC1RB_1RF0RB_1RA1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1RE1RD_0RC1LB_1LF0LB_1LA1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RA1RD_---1LE_1LF0LE_1LC0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LA1LD_---1RE_1RF0RE_1RC0RF_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RA1RD_0RG1LE_---0LF_0LG1LB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LA1LD_0LG1RE_---0RF_0RG1RB_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0LC_0LE1LF_0RG0LB_---1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD0RC_0RE1RF_0LG0RB_---1LG_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_11 : ~halts (TM_from_str "1RB0RG_1LC0LE_---0LD_0RE0LG_1LF1RA_1LD0LB_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---0RD_0LE0RG_1RF1LA_1RD0RB_1RE1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_12 : ~halts (TM_from_str "1RB0RG_1LC0LE_---1RD_1RF1LB_1RD0LD_0LA0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---1LD_1LF1RB_1LD0RD_0RA0RG_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_769_13 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LB1LD_0RB0LE_1LF1LG_1RA1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RB1RD_0LB0RE_1RF1RG_1LA1RD_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_14 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RD0LB_1RA1RC_1LF---_1RG1LB_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LD0RB_1LA1LC_1RF---_1LG1RB_0LC0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_15 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RE0LD_0LC1LF_1RE0RA_0LC0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LE0RD_0RC1RF_1LE0LA_0RC0LC_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_769_16 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RG0LD_0LE0LC_0LF1LC_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LG0RD_0RE0RC_0RF1RC_1LA0RA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_769_17 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD1LB_1RE0LD_1RF1LB_0RA---_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD1RB_1LE0RD_1LF1RB_0LA---_1RG1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_18 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD1LB_1RE0LD_1RF1LC_0RA1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD1RB_1LE0RD_1LF1RC_0LA1LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_769_19 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_0LB0LD_1RA0RF_0RE1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_0RB0RD_1LA0LF_0LE1RD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_769_20 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_0LB0LD_1RA0RF_0RE1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_0RB0RD_1LA0LF_0LE1RD_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_21 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0LD_1LA1LB_---0LC_1RG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF0RD_1RA1RB_---0RC_1LG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_22 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0LD_1LA1LB_---0LC_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF0RD_1RA1RB_---0RC_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_23 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LB_1RE0RA_0RD0LF_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RB_1LE0LA_0LD0RF_0RD1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_769_24 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LB_1RE0RA_0RD0RA_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RB_1LE0LA_0LD0LA_0RD1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
