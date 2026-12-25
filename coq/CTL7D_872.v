(* CTL7D_872.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 872) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_00 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD1RA_1LE1RG_1LB0LF_0LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD1LA_1RE1LG_1RB0RF_0RE1RE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_01 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RF_1LE1RG_1RA0LE_1RE0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LF_1RE1LG_1LA0RE_1LE0RD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_02 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD1RF_1LE0RC_0LD1RA_1LG---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD1LF_1RE0LC_0RD1LA_1RG---_0RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_03 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD1RF_1LE0RC_0LD1RA_1LG---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD1LF_1RE0LC_0RD1LA_1RG---_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0LE_1RF0LA_---0LC_0RG0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0RE_1LF0RA_---0RC_0LG0RF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0LF_1RF0LA_---0LB_0RG0LC_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0RF_1LF0RA_---0RB_0LG0RC_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0LF_1RF0LA_---0LB_0RG0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0RF_1LF0RA_---0RB_0LG0RF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RC_1RF0LA_---0LB_0RG0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LC_1LF0RA_---0RB_0LG0RF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_872_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_1LG0LA_---1RF_1LD0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LF_1RG0RA_---1LF_1RD0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_872_09 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_1RE1LD_---1RF_1LG0RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LF_1LE1RD_---1LF_1RG0LD_1RD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_872_10 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_1RG0LA_---1RF_1LD0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LF_1LG0RA_---1LF_1RD0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_11 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0LA_0RE---_1RF0LC_1LG1RG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0RA_0LE---_1LF0RC_1RG1LG_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_12 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RA_1RE0RG_1LA1LF_1RC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LA_1LE0LG_1RA1RF_1LC0RF_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_13 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1RE0RG_1LB0LF_1RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LB_1LE0LG_1RB0RF_1LA1RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_14 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RG_0LA0RA_---1LF_0LA0LB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LG_0RA0LA_---1RF_0RA0RB_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_15 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LC_0LE0RG_---1LF_0LA1LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RC_0RE0LG_---1RF_0RA1RE_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_16 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LC_1LA0RG_---1LF_0LA1LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RC_1RA0LG_---1RF_0RA1RE_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_17 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_0RE0RA_1RF1LG_1LA---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_0LE0LA_1LF1RG_1RA---_0RA1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_18 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_0RE0RA_1RF1LG_1RG---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_0LE0LA_1LF1RG_1LG---_0RA1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_19 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RG_0LA1RF_1RF1LE_---0RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LG_0RA1LF_1LF1RE_---0LG_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_20 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD---_1LD0LE_1RE0RF_1LG1RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD---_1RD0RE_1LE0LF_1RG1LG_0RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_872_21 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD---_1RE0RG_0LE1LF_1RD0LA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD---_1LE0LG_0RE1RF_1LD0RA_1LF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_872_22 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0RG_1LD0LE_1RA0LA_---1LG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD0LG_1RD0RE_1LA0RA_---1RG_0RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_872_23 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0RG_1LE0LA_1RF0LC_---1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD0LG_1RE0RA_1LF0RC_---1LG_1RD0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_872_24 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0RG_1LE0LA_1RF1LE_---1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD0LG_1RE0RA_1LF1RE_---1LG_1RD0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
