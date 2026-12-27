(* CTL7D_4721.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4721) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_00 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RG_0LE0LE_1LF1LC_1RC1LE_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LG_0RE0RE_1RF1RC_1LC1RE_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4721_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_0LF1LA_1LD0RA_1RE1RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA---_0RF1RA_1RD0LA_1LE1LG_1LF1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1LD_1RF0LF_1RG1LA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1RE1RD_1LF0RF_1LG1RA_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RC_0LA1LA_0LB1LF_0LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LC_0RA1RA_0RB1RF_0RG0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_1RE1LA_0LF1LE_0RA1LD_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD---_1LE1RA_0RF1RE_0LA1RD_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1RD_1LD1LA_0RF0LG_0RD1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1LD_1RD1RA_0LF0RG_0LD1RF_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_06 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0LC_1LF1LA_1LC1RG_1RE0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0RC_1RF1RA_1RC1LG_1LE0LG_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1LF1LE_0RA1LD_0LA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1RF1RE_0LA1RD_0RA1RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LF_0LE1LD_0RF1LE_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RF_0RE1RD_0LF1RE_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LC---_1LB0LG_1RC1LE_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RC---_1RB0RG_1LC1RE_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_1RE1LA_1LG1RA_0RB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_1LE1RA_1RG1LA_0LB0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_11 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1LD_1RE1LG_1RF0RD_1LD0LB_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_---1RD_1LE1RG_1LF0LD_1RD0RB_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4721_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LD_0RE1LA_1LC0RF_1LG0RE_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RD_0LE1RA_1RC0LF_1RG0LE_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LA_1RE1LD_0RF0RG_1LC0LD_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RA_1LE1RD_0LF0LG_1RC0RD_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_14 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_0RE1LG_1RB0LD_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_0LE1RG_1LB0RD_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_15 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_1LE0LG_0RB0RE_0RB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_1RE0RG_0LB0LE_0LB1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_16 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_0LE---_1RA1LE_1RG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LA_0RE---_1LA1RE_1LG1RF_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LC0LD_0LG1LE_1RA1LD_0RB1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RC0RD_0RG1RE_1LA1RD_0LB1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_18 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1RD_1RE1RD_0RF0LA_1LF1LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1LD_1LE1LD_0LF0RA_1RF1RG_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_19 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LC_1LE0RG_0LG0LF_1RE1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RC_1RE0LG_0RG0RF_1LE1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4721_20 : ~halts (TM_from_str "1RB0LG_1LC1LF_---0RD_1RF1RE_1RD0LF_1LA0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_---0LD_1LF1LE_1LD0RF_1RA0LD_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_21 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD1LC_1RE1RA_1RA0RF_---1RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RD1RC_1LE1LA_1LA0LF_---1LA_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_22 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1LE0LD_1LF1LA_1RG0RC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_1RE0RD_1RF1RA_1LG0LC_1RD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_23 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---0LE_0RA1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---0RE_0LA1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4721_24 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_1RE0RE_1LG0LF_0RD1RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_1LE0LE_1RG0RF_0LD1LA_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
