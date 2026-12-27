(* CTL7D_4561.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4561) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RF_0RE---_1LF0LG_1LA0LF_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LF_0LE---_1RF0RG_1RA0RF_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LC0LD_0LD1LA_0RE0RB_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RC0RD_0RD1RA_0LE0LB_1RG0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4561_02 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RC_1LE1RD_1RB0LA_0LA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0LC_1RE1LD_1LB0RA_0RA1LG_1RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_03 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LA0LB_0RD1RE_0RE0RF_1RC---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1RA0RB_0LD1LE_0LE0LF_1LC---_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_04 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LC0LD_0LE1LD_1RF1LG_1RA0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1RC0RD_0RE1RD_1LF1RG_1LA0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_05 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LC0LD_0LE1LD_1RF---_1RA0RF_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_1RC0RD_0RE1RD_1LF---_1LA0LF_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RA_1LE---_0LF0RB_0RD1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LA_1RE---_0RF0LB_0LD1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_0LE1LA_0RF1LC_1LE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_0RE1RA_0LF1RC_1RE1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_08 : ~halts (TM_from_str "1RB0LG_1LC---_1RA1RD_0RC1RE_1RF1RB_0LA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LA1LD_0LC1LE_1LF1LB_0RA0RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_09 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE1RD_1RC0RB_0RD0LF_1LA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE1LD_1LC0LB_0LD0RF_1RA1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RB1LD_0LE0RF_1RC0LA_---0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LB1RD_0RE0LF_1LC0RA_---0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_11 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF1LD_0LE---_0LC0LE_1LA0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF1RD_0RE---_0RC0RE_1RA0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_12 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1LD_0LE0LC_1RE0LF_1RB0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1RD_0RE0RC_1LE0RF_1LB0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0RF---_1RC1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0LF---_1LC1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_14 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RG_0LF0LF_1RA1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE1LG_0RF0RF_1LA1RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LD0LB_1RE0LF_---1RA_1RC1LG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1RD0RB_1LE0RF_---1LA_1LC1RG_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_16 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1LD_1LE0LC_0RA0LG_0RD1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1RD_1RE0RC_0LA0RG_0LD1RC_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_17 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1LE1LF_0RD---_0RG0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1RE1RF_0LD---_0LG0RC_0LB1LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_18 : ~halts (TM_from_str "1RB0RC_1LA0RE_---1RD_1LE0LG_1RG1LF_0RD1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_---1LD_1RE0RG_1LG1RF_0LD1RG_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_19 : ~halts (TM_from_str "1RB0RC_1LA0RF_---1RD_1LD0LE_1LF1RA_1RE1LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_---1LD_1RD0RE_1RF1LA_1LE1RG_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4561_20 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RB0LD_0LE1LC_1RA0LF_0LG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LB0RD_0RE1RC_1LA0RF_0RG0LB_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4561_21 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD0LB_1RE1LF_0RA1RE_0RC0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD0RB_1LE1RF_0LA1LE_0LC0LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA0LD_0RA1LE_0LF0LC_0LG---_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA0RD_0LA1RE_0RF0RC_0RG---_1RC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_23 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LC1LD_0LE0LG_0LF0RA_1RA---_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1RC1RD_0RE0RG_0RF0LA_1LA---_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4561_24 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LG1LA_1RA0LB_1RB0RF_1LB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1RG1RA_1LA0RB_1LB0LF_1RB0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
