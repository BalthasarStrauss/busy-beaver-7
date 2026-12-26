(* CTL7D_2095.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2095) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_00 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RD0LB_1LE1RC_1RB0RA_0LC1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LD0RB_1RE1LC_1LB0LA_0RC1LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_01 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RE0LD_0LC0LB_0RA1RE_0RA1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LE0RD_0RC0RB_0LA1LE_0LA1LD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_02 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RE0LD_0LC0LB_0RA1RE_0RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LE0RD_0RC0RB_0LA1LE_0LA1LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_03 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LD0LC_0LE0LB_1RA0RD_---0RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RD0RC_0RE0RB_1LA0LD_---0LA_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_04 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LD0LC_0LE0LB_1RA1RA_---0RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RD0RC_0RE0RB_1LA1LA_---0LA_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_05 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LE0LD_1LB1LD_1RF0LC_1LA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RE0RD_1RB1RD_1LF0RC_1RA0LE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_06 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LE0RD_---1RC_1RF0RB_0LB0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RE0LD_---1LC_1LF0LB_0RB0LA_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_07 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LB_1RE1RD_1LB0RA_1RE1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD0RB_1LE1LD_1RB0LA_1LE1RB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_08 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD1RC_1LE0RA_---0LB_0LE0LG_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD1LC_1RE0LA_---0RB_0RE0RG_0LG0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_09 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RE0LD_0LB1RF_---1RA_1LB0RD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LE0RD_0RB1LF_---1LA_1RB0LD_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_10 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RE1LD_1LE0LB_1LA1LC_---0LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LE1RD_1RE0RB_1RA1RC_---0RC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2095_11 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2095_12 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_13 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LA1LD_1LE---_1LF0LB_0RG1LB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0RA1RD_1RE---_1RF0RB_0LG1RB_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2095_14 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD1LB_---1RE_0RD1LF_1RA1RF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD1RB_---1LE_0LD1RF_1LA1LF_1RC0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2095_15 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD1LB_---1RE_0RD1RF_1RA1RF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD1RB_---1LE_0LD1LF_1LA1LF_1RC0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_16 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LA1LD_1RE---_1RC0LF_0LC0LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RA1RD_1LE---_1LC0RF_0RC0RE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_17 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE0LD_0LE---_1RF1RB_1LB1RF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE0RD_0RE---_1LF1LB_1RB1LF_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_18 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE1LD_1LE0LE_1RF0LB_---1RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE1RD_1RE0RE_1LF0RB_---1LA_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_19 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RA1RD_0RE1LD_---0LF_1LB0RF_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LA1LD_0LE1RD_---0RF_1RB0LF_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_20 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RA1RD_1LB0LE_---1LF_1RA0LD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LA1LD_1RB0RE_---1RF_1LA0RD_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_21 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD1LB_1RE0LD_0RF---_0RA0LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LD1RB_1LE0RD_0LF---_0LA0RF_0LD0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_22 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD1LB_1RE0LD_0RF---_0RA1RB_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LD1RB_1LE0RD_0LF---_0LA1LB_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2095_23 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD1RC_1LE1RF_1LB1LD_---0RA_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LD1LC_1RE1LF_1RB1RD_---0LA_0RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2095_24 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_1LA0RF_---0LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_1RA0LF_---0RG_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
