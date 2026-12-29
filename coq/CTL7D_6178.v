(* CTL7D_6178.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_00 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RE1LF_0RD0LA_1LB0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LE1RF_0LD0RA_1RB0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6178_01 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RB_0LE---_1LF1LA_0LG0RB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LB_0RE---_1RF1RA_0RG0LB_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_03 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RB_0LE---_1LF1LA_0LG1LB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LB_0RE---_1RF1RA_0RG1RB_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_04 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RF_0LE0LA_1LG0RA_1LE0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LF_0RE0RA_1RG0LA_1RE0LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_05 : ~halts (TM_from_str "1RB1RC_1LC0LA_1RD0LB_1LF0RE_0RA---_0RG0LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1LD0RB_1RF0LE_0LA---_0LG0RF_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_06 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RC_0RA0LE_1LB1LC_0LD0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LC_0LA0RE_1RB1RC_0RD0RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6178_07 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1RG_0LE---_1RC1LF_1LG1LA_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1LD1LG_0RE---_1LC1RF_1RG1RA_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_08 : ~halts (TM_from_str "1RB1RD_0RC1LC_1RD1LG_1LE0RB_---0LF_0LB0LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RC_1LD1RG_1RE0LB_---0RF_0RB0RA_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_09 : ~halts (TM_from_str "1RB1RD_1LB0LC_1LD0LD_0RE0RG_0LB0RF_1RD---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0RC_1RD0RD_0LE0LG_0RB0LF_1LD---_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6178_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1LB_0RE1RA_1RC---_1RC0LG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1RB_0LE1LA_1LC---_1LC0RG_0RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_11 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LG1RA_0RE0RF_1LB---_1LF0RB_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RG1LA_0LE0LF_1RB---_1RF0LB_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LG0RA_1LE0RB_1LC0LF_1LE---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RG0LA_1RE0LB_1RC0RF_1RE---_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6178_13 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RA1LD_1LC0LC_1LG0RB_1LE1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LA1RD_1RC0RC_1RG0LB_1RE1LB_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_14 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LB1LD_1RD1RA_1LB0RE_---1LG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RB1RD_1LD1LA_1RB0LE_---1RG_0LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_15 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RE_1LF1RE_1LD0RC_0LG1LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0LE_1RF1LE_1RD0LC_0RG1RA_1RC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_16 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD0RE_1LG0RA_1LF0RC_0LD1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_1RD0LE_1RG0LA_1RF0LC_0RD1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_17 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LE1LD_1LC0LD_1RA0LC_0RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_0RE1RD_1RC0RD_1LA0RC_0LA0LG_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_18 : ~halts (TM_from_str "1RB1RF_0RC1LB_0RD1RG_1LE---_0LF0LA_1LE0LE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_0LD1LG_1RE---_0RF0RA_1RE0RE_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_19 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1RE1LE_0RA0LB_1RB1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_---1RD_1LE1RE_0LA0RB_1LB1LG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_20 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0RA_0LG0LE_0RB0RF_0LG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0LA_0RG0RE_0LB0LF_0RG---_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_21 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LB_1LB1RF_1LG0LA_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0RB_1RB1LF_1RG0RA_1LG---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_22 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD1LG_1LE0RF_0RA0LB_0RC0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD1RG_1RE0LF_0LA0RB_0LC0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_23 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD0RG_1LE0RG_1LC0LF_1RB---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD0LG_1RE0LG_1RC0RF_1LB---_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6178_24 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LA_1LE---_1RC0LF_0LB1LE_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RA_1RE---_1LC0RF_0RB1RE_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
