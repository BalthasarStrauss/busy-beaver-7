(* CTL7D_4760.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4760) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_00 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RG_1RF0LE_1LD0LD_1LD0RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LG_1LF0RE_1RD0RD_1RD0LC_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4760_01 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_1RE0LD_1LF1RG_0RB0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_1LE0RD_1RF1LG_0LB0RC_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_02 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LF1LG_---0RD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RB_1RB1LC_0RF1RG_---0LD_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_03 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD1LC_0RE0LA_1LD1RF_0RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD1RC_0LE0RA_1RD1LF_0LA1LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4760_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0RE1LG_1LA0LF_0LD0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0LE1RG_1RA0RF_0RD0RF_0RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LF0LD_0RD1LE_0LB1LG_1LA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RF0RD_0LD1RE_0RB1RG_1RA0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4760_06 : ~halts (TM_from_str "1RB0RC_0LC0LD_0LE0RD_1LC1RG_1LF0RB_1RD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RD_0RE0LD_1RC1LG_1RF0LB_1LD0LB_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4760_07 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LC0LE_1LD0RA_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE0RD_1RC0RE_1RD0LA_1LA1LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4760_08 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RG_1LE1LC_0LA0LF_0LC0LC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LG_1RE1RC_0RA0RF_0RC0RC_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_09 : ~halts (TM_from_str "1RB0RC_1LA---_1LE1RD_0RC1RA_0LF0LE_1RG0LC_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE1LD_0LC1LA_0RF0RE_1LG0RC_1LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_10 : ~halts (TM_from_str "1RB0RC_1LA1RB_1LD1RC_0LG1LE_1RF0LD_---1RE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LB_1RD1LC_0RG1RE_1LF0RD_---1LE_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LC_1RA1LF_0RG1LF_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RC_1LA1RF_0LG1RF_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_12 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0RF_1LA0LD_1RA1RG_0LB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD0LF_1RA0RD_1LA1LG_0RB0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4760_13 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LB0LD_0LB1RE_0RF---_0RA0RG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RC_1RB0RD_0RB1LE_0LF---_0LA0LG_0LD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_14 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RF_1RG0RE_0RA1LF_0LE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1LF_1LG0LE_0LA1RF_0RE1RF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_15 : ~halts (TM_from_str "1RB0RD_1LC---_1RF1RA_1RE0LF_0RC0LC_1LG1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LF1LA_1LE0RF_0LC0RC_1RG1RG_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_16 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_0RE0RC_1LB0RF_0LB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RB_0LE0LC_1RB0LF_0RB0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_17 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LD_1RE0LC_1RF0LD_0LB---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD1RD_1LE0RC_1LF0RD_0RB---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_18 : ~halts (TM_from_str "1RB0RD_1RC0LA_1RD0RB_1LE1RF_1LB0LE_1RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1LD0LB_1RE1LF_1RB0RE_1LG0LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_19 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RG_1RE0LD_1RF---_1LB0RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LG_1LE0RD_1LF---_1RB0LB_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_20 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD---_0LF1LE_1RG0LD_1RC0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD---_0RF1RE_1LG0RD_1LC0RF_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_21 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_0LA0LE_1LC0RE_---1LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_0RA0RE_1RC0LE_---1RA_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_22 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_0LA0LE_1LC0RE_---0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LF_0RA0RE_1RC0LE_---0LG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_23 : ~halts (TM_from_str "1RB0RD_1RC1RD_0RD0LG_1LE1RA_0LF1LF_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_0LD0RG_1RE1LA_0RF1RF_1RC0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4760_24 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD0LA_0LE1RE_1RF1LG_1RD1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_1RD0RA_0RE1LE_1LF1RG_1LD1LC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
