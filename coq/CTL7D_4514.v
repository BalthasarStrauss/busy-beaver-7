(* CTL7D_4514.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4514) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_00 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LA0RD_1RE1LD_---1RC_0LG1LF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RA0LD_1LE1RD_---1LC_0RG1RF_0LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4514_01 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LB_1LG0RE_1LD1RF_1RD0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RB_1RG0LE_1RD1LF_1LD0LC_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_02 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD0RA_1LE1LD_0LA0RG_1LA0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD0LA_1RE1RD_0RA0LG_1RA0RC_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE1LD_1LA0RA_0RA1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_0RE1RD_1RA0LA_0LA1LA_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD0LC_1LA0RE_1RF1RA_1RD1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD0RC_1RA0LE_1LF1LA_1LD1RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_05 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA1LD_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA1RD_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_06 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1LC1RA_---0LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1RC1LA_---0RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_07 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RF1LD_1LE1LG_0LC---_1RA0LE_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LF1RD_1RE1RG_0RC---_1LA0RE_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_08 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1LD_1RD1LE_1RF1LB_1RA1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LF1RD_1LD1RE_1LF1RB_1LA1RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_09 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_0LE1LC_1RA1RF_0RG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LF_0RE1RC_1LA1LF_0LG---_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_10 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LE0LD_1RA---_0LG1LF_1LF1LB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RE0RD_1LA---_0RG1RF_1RF1RB_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_11 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0RF1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0LF1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_12 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0RG_1LE1LA_0LF0LE_1RB---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0LG_1RE1RA_0RF0RE_1LB---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_13 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RA_1LB0RF_0LD1LG_1RD---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1LA_1RB0LF_0RD1RG_1LD---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_14 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LB1LD_0LC1LD_0RA1RF_1RG0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1RB1RD_0RC1RD_0LA1LF_1LG0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_15 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LD_1RE0LF_1RA0RC_1LG1LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RD_1LE0RF_1LA0LC_1RG1RF_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_16 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA0LD_0RA1LE_0LF0LC_0LG---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA0RD_0LA1RE_0RF0RC_0RG---_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_17 : ~halts (TM_from_str "1RB0RD_1RC0RF_0RD---_1LE0LD_1LA1LD_1RG1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_0LD---_1RE0RD_1RA1RD_1LG1LG_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_18 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1LF_0LE1LD_1LC1LD_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1RF_0RE1RD_1RC1RD_0LG1LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_19 : ~halts (TM_from_str "1RB0RE_0LC1LF_---1LD_1RA0LB_1RD0RA_1LG1LD_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RF_---1RD_1LA0RB_1LD0LA_1RG1RD_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_20 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1LE1LD_1LF0LD_0LC1RF_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG0RD_1RE1RD_1RF0RD_0RC1LF_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LB_0RE1LC_0RF1RA_0LA1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD1RB_0LE1RC_0LF1LA_0RA1LE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4514_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA0LE_0RF0LF_1RD1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA0RE_0LF0RF_1LD1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4514_23 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LF0LD_1LE---_0LC1RA_1RB1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LG_1RF0RD_1RE---_0RC1LA_1LB1RD_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4514_24 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LC1LD_1LE0LD_1LA1LF_1RA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RC1RD_1RE0RD_1RA1RF_1LA---_0LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
