(* CTL7D_4787.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4787) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LC1LA_1RA0RE_0RF0LF_1LG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_0RC1RA_1LA0LE_0LF0RF_1RG1RA_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LA_1LE0LB_1RB1RF_---1RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RA_1RE0RB_1LB1LF_---1LG_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_0RG1RE_1RF1RE_0LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_0LG1LE_1LF1LE_0RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4787_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1LE0RB_---0LB_0LG---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1RE0LB_---0RB_0RG---_0RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LA_0RG1LE_1RF1RE_0LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RA_0LG1RE_1LF1LE_0RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LF_0LA1RE_0LG0RD_1LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RF_0RA1LE_0RG0LD_1RC0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0RE_1RF1LE_---1RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0LE_1LF1RE_---1LG_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1LB_1RE0LE_1RA---_0RC1RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD1RB_1LE0RE_1LA---_0LC1LG_0RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RE0LE_1LC1RF_0RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LE0RE_1RC1LF_0LG---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LD0LE_1RB0RE_0LC1LF_0RD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RD0RE_1LB0LE_0RC1RF_0LD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_0RD1LB_0LG0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_0LD1RB_0RG0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_11 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0RE_1LE0LA_1RB0LF_0LG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0LE_1RE0RA_1LB0RF_0RG1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_12 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RF1LD_1LE---_1RF1RB_1LB0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LF1RD_1RE---_1LF1LB_1RB0LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_13 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD1RF_1LE1RG_1RA1LF_1RB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD1LF_1RE1LG_1LA1RF_1LB0RE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4787_14 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD---_0LF0LE_1RD0RA_0LG1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD---_0RF0RE_1LD0LA_0RG1RG_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_15 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD1RG_0RE0LF_1LF1RA_1LD1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1LD1LG_0LE0RF_1RF1LA_1RD1RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_16 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_1LE0LA_1RB0RC_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_1RE0RA_1LB0LC_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_17 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_1LE0LA_1RB0RG_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_1RE0RA_1LB0LG_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_18 : ~halts (TM_from_str "1RB1LD_0LC1RE_---0LD_1LA1RF_1RA0RC_0RG0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_---0RD_1RA1LF_1LA0LC_0LG0RG_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_19 : ~halts (TM_from_str "1RB1LD_0LC1RG_0LD1LC_1RE1LF_1LE0RA_---0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_0RD1RC_1LE1RF_1RE0LA_---0RA_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_20 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0RA_1RC0LE_0LF1LE_0LG0LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0RD0LA_1LC0RE_0RF1RE_0RG0RA_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_21 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LC0LA_1LA0LA_0RF1RE_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RC0RA_1RA0RA_0LF1LE_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_22 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0LA_1LE0RF_0LB0LD_0RC1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD0RA_1RE0LF_0RB0RD_0LC1LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_23 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RD_0RE1LG_0LA1LF_1LE0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LD_0LE1RG_0RA1RF_1RE0RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4787_24 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_0RC0RF_1LA0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_0LC0LF_1RA0LG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
