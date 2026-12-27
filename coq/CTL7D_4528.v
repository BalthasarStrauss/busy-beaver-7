(* CTL7D_4528.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4528) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_00 : ~halts (TM_from_str "1RB---_0LC0LF_0RE1RD_1LC1RE_1LB0RD_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LE1LD_1RC1LE_1RB0LD_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_01 : ~halts (TM_from_str "1RB---_0LC1RD_0RE1LA_1LE0RB_0RB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LE1RA_1RE0LB_0LB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4528_02 : ~halts (TM_from_str "1RB---_0LC1RD_1RG1LA_1LE0LB_0LE1LF_1LB0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LG1RA_1RE0RB_0RE1RF_1RB0RF_0LG0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_03 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0LD_1LA0LD_1LF0RF_0RB0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0RD_1RA0RD_1RF0LF_0LB0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC0RG_0RD1LF_0LC0LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC0LG_0LD1RF_0RC0RB_1RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4528_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RG_1LE0LD_0LG1LF_1RE1RD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LG_1RE0RD_0RG1RF_1LE1LD_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_06 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LG_0RE0LE_0LA1RF_1RC0RF_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RG_0LE0RE_0RA1LF_1LC0LF_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1LD_1LE0LD_0RF1RG_0RG0RB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LF1RD_1RE0RD_0LF1LG_0LG0LB_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_08 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_0RA0LF_1LD0RB_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE0RD_0LA0RF_1RD0LB_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_09 : ~halts (TM_from_str "1RB---_1LC1RF_---1LD_0LE0LD_0RA1RG_0RF0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_---1RD_0RE0RD_0LA1LG_0LF0LA_1LG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0LD_1LE0LG_1LA0LE_1LD0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF0RD_1RE0RG_1RA0RE_1RD0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_11 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_1RE0LE_0LE1LF_1LA0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LG0RD_1LE0RE_0RE1RF_1RA0RF_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_12 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LG_0LE1LG_1LE0LF_0LA1LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RG_0RE1RG_1RE0RF_0RA1RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LB_1LE0LD_0LA0LG_1RF0RE_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RB_1RE0RD_0RA0RG_1LF0LE_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4528_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LA0LE_0LE1LC_0RF0RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_1RA0RE_0RE1RC_0LF0LG_0RB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_15 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LB_0LE0LD_0RF1RA_1RF1RG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RB_0RE0RD_0LF1LA_1LF1LG_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_16 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LB_1LE0LD_0RF1RG_1RF0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RB_1RE0RD_0LF1LG_1LF0RE_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_17 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LD1LF_0LE1RG_0RA0RE_1LG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1RD1RF_0RE1LG_0LA0LE_1RG---_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_18 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_0LE1LF_0RA0RE_1LG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_0RE1RF_0LA0LE_1RG---_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_19 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_1RE---_0RF1LA_0RF1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_1LE---_0LF1RA_0LF1LG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_20 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RF0LD_1RE---_0RE0LC_0RG1LA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LF0RD_1LE---_0LE0RC_0LG1RA_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_21 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_1LG1LA_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_1RG1RA_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_22 : ~halts (TM_from_str "1RB0LA_1LC0LG_---0LD_1RE0LC_0RE1RF_1LG0RF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_---0RD_1LE0RC_0LE1LF_1RG0LF_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4528_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RB0LD_1RE---_0RE0RF_1LB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LB0RD_1LE---_0LE0LF_1RB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4528_24 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG0LD_1LA---_0RE1RF_1LF0LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG0RD_1RA---_0LE1LF_1RF0RC_0RG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
