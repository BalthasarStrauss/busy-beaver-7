(* CTL7D_4472.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4472) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0LE_0RD0RF_1RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1LA1RD_0RB0RE_0LD0LF_1LE0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_01 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE0LD_1LA1LB_1RB1RF_0RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE0RD_1RA1RB_1LB1LF_0LE0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_02 : ~halts (TM_from_str "1RB0RB_1LC0LF_---1RD_0RD1RE_1LF0LC_1LG1LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_---1LD_0LD1LE_1RF0RC_1RG1RA_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_03 : ~halts (TM_from_str "1RB0RC_1LA---_1RC1RD_1LE0RA_1LF0LE_1RA1LG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LC1LD_1RE0LA_1RF0RE_1LA1RG_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LG1RD_1RE0LC_1LF0RD_1RB1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RG1LD_1LE0RC_1RF0LD_1LB1RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA1LD_0LC1LE_1RF1LG_---1RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LA1RD_0RC1RE_1LF1RG_---1LE_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RF1LD_1LA0LC_1LB1RB_0LB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LF1RD_1RA0RC_1RB1LB_0RB0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_07 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE0RG_0RA0LD_1LD1RA_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE0LG_0LA0RD_1RD1LA_0RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_08 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LC_0LE1LA_1LF1LE_0RG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RC_0RE1RA_1RF1RE_0LG0RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_0RB0LD_0RC0LB_1RF1RC_1RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0LB0RD_0LC0RB_1LF1LC_1LG---_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_10 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0LA_0RE0LE_1LG1RF_1RC0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0RA_0LE0RE_1RG1LF_1LC0LF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_11 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_0RG1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_0LG1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4472_12 : ~halts (TM_from_str "1RB1LD_0LC---_1LG1RD_1LC0RE_0RF0RD_0LD1RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RG1LD_1RC0LE_0LF0LD_0RD1LD_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LE_0RC0LD_1LD0LF_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0RE_0LC0RD_1RD0RF_1LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_14 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_0RG0LA_0LF1LA_0RC1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_0LG0RA_0RF1RA_0LC1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_15 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RD_1RG0LA_0LF1LA_0RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD0LD_1LG0RA_0RF1RA_0LA1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_16 : ~halts (TM_from_str "1RB1RA_0LC0RE_0LD1LC_1LA1LF_1RA0LA_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_0RD1RC_1RA1RF_1LA0RA_1RD0RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_17 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD1RA_0RC0LE_1LF0RE_0LD0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD1LA_0LC0RE_1RF0LE_0RD0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_18 : ~halts (TM_from_str "1RB1RE_0LC0RB_0LD1LC_1LE1LF_1RA1RB_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LB_0RD1RC_1RE1RF_1LA1LB_0RG0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_19 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LD0RD_0RE1LG_1RF---_0RB1RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0RD0LD_0LE1RG_1LF---_0LB1LA_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_20 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_0LE0RD_1LB0LE_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0LA0RD_0RE0LD_1RB0RE_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4472_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE1LB_0RB---_0RC0RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1RE1RB_0LB---_0LC0LG_0RE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4472_22 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LA_0LE0LF_1RA1LD_0LA---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RA_0RE0RF_1LA1RD_0RA---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
