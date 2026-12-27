(* CTL7D_4086.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4086) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_01 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LG1RD_0RC1LE_---0LF_1RD0LD_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1RG1LD_0LC1RE_---0RF_1LD0RD_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_02 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LG1RD_0RC1LE_---1LF_1RA1RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1RG1LD_0LC1RE_---1RF_1LA1LG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD0LD_1RA0LG_0LD1RF_0RE---_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD0RD_1LA0RG_0RD1LF_0LE---_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_04 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RE0RD_1RE0LB_0RA1LF_1RG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0LE0LD_1LE0RB_0LA1RF_1LG---_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_05 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0LB_1LE1LG_1RF1RE_---1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1RD0RB_1RE1RG_1LF1LE_---1LG_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LG_0RF1LF_0LA1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RG_0LF1RF_0RA1RB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_0LB1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_0RB1RC_1RG1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_09 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LA1LC_1LG1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RA1RC_1RG1RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RE0LD_1LC1LC_1RG0LF_---1LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LE0RD_1RC1RC_1LG0RF_---1RA_0LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LD1LB_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1RD1RB_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LF0LD_1RE0LF_1RA0RD_0LA1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RF0RD_1LE0RF_1LA0LD_0RA1RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4086_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_0RE1LG_1RF---_0LB1RC_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_0LE1RG_1LF---_0RB1LC_1RF0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_14 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RG1LD_1RE1LC_1RG1LF_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_0LG1RD_1LE1RC_1LG1RF_1LA0RB_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4086_15 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_0LE1LF_1LA1LC_1LG0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_0RE1RF_1RA1RC_1RG0LE_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_16 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD1RA_0LE---_0LG0LF_0LB1LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD1LA_0RE---_0RG0RF_0RB1RE_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_17 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RA0LD_0LB0LE_0LA1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LA0RD_0RB0RE_0RA1RF_---0RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_18 : ~halts (TM_from_str "1RB0RC_1RC---_1LC0RD_0LE1LD_1RG1LF_1LD0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RC0LD_0RE1RD_1LG1RF_1RD0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_19 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD1LC_1RE1LB_0LC1RF_0RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD1RC_1LE1RB_0RC1LF_0LG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4086_20 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LE_0RE0RA_1LE0LF_0LB1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RE_0LE0LA_1RE0RF_0RB1LA_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_21 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD0LA_1RE1LD_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB0RC_1RD0RA_1LE1RD_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_22 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RB_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1RD0LB_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_23 : ~halts (TM_from_str "1RB0RD_0LC0LD_---1LD_1RE0LE_1RF1LB_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_---1RD_1LE0RE_1LF1RB_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4086_24 : ~halts (TM_from_str "1RB0RD_0LC0RF_---0RD_1LE0LF_1LA1LE_0LG0RE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_---0LD_1RE0RF_1RA1RE_0RG0LE_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
