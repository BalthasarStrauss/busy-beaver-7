(* CTL7D_267.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 267) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_267_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA0LD_0RB1RC_1RF1RD_---0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA0RD_0LB1LC_1LF1LD_---0LG_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA0RA_1LB1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RC_1RA0LA_1RB1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA0RA_1RF1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RC_1RA0LA_1LF1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF0LD_1LA1RD_1RF1RG_0RB1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RF0RD_1RA1LD_1LF1LG_0LB1LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_267_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RA1LD_0LC1LC_0RG1RF_0RB0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LA1RD_0RC1RC_0LG1LF_0LB0LB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LB_1RA0RC_0LF0RG_1LB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LD0RB_1LA0LC_0RF0LG_1RB1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LG_0RB---_1RG1RF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LF0RD_1RA0RG_0LB---_1LG1LF_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG1LD_1LE0LA_1RF0LC_1RA0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG1RD_1RE0RA_1LF0RC_1LA0LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG1LD_1LE0LA_1RF1RG_1RA0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG1RD_1RE0RA_1LF1LG_1LA0LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RC_0LE---_1LA0LF_1RB0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LC_0RE---_1RA0RF_1LB0RG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RC_0LE---_1LA0LF_1RB0LG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LC_0RE---_1RA0RF_1LB0RG_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_267_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG1LD_0LE1LE_1LA0RB_0LE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RG1RD_0RE1RE_1RA0LB_0RE1LB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_267_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0LB_0RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0RB_0LA0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0LB_0RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0RB_0LA1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_0LG0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_0RG0LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_267_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_0RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_0LA0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_16 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1LD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1RD1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_17 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1LF1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1RF1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_18 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1LG1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1RG1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_19 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1RD0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1LD0LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_20 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1LD0LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_21 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1RD1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1LD1LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LD_1RE1LD_1LA0RA_1RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RD_1LE1RD_1RA0LA_1LD1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE0LD_0LB0RD_1LA0LE_1RG---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE0RD_0RB0LD_1RA0RE_1LG---_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_24 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE0LD_0LB1LC_1LA0LE_1RG---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE0RD_0RB1RC_1RA0RE_1LG---_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
