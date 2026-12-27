(* CTL7D_3092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3092) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LC_1RE1RG_1RF0RA_0LB0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RC_1LE1LG_1LF0LA_0RB0LA_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_01 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RD_1LE1RB_1LF0LE_1LB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LD_1RE1LB_1RF0RE_1RB0LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_02 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD---_1RE1RG_1RF0RB_1LG0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD---_1LE1LG_1LF0LB_1RG0RG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_03 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---0RA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---0LA_0RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3092_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_1LA0LE_1LB1LA_0RG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LF_1RA0RE_1RB1RA_0LG0RA_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LE_1RG1RA_1RF0LC_0LE---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RE_1LG1LA_1LF0RC_0RE---_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_07 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LD1LC_0RE0LA_0RA1RE_0LB0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_1RD1RC_0LE0RA_0LA1LE_0RB0LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_08 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE1RD_0RC1RD_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE1LD_0LC1LD_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_09 : ~halts (TM_from_str "1RB1LF_0LC1RC_1RD1LA_1RE0LD_1RA0RG_1RG1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LC_1LD1RA_1LE0RD_1LA0LG_1LG1RB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_10 : ~halts (TM_from_str "1RB1LF_0RC0LC_1RD0LA_1RE1RA_1LA1LG_---0LC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1LD0RA_1LE1LA_1RA1RG_---0RC_1RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LC_0LE---_1LA1RE_0LC1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD0RC_0RE---_1RA1LE_0RC1RG_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0LF_1RE1RG_1LF0RA_1RE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD0RF_1LE1LG_1RF0LA_1LE0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0LA_1LE1RF_0RG1RA_1LA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0RA_1RE1LF_0LG1LA_1RA1RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_14 : ~halts (TM_from_str "1RB1LF_0RC1LB_0RD0LF_1LE0RC_1LA0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_0LD0RF_1RE0LC_1RA0RG_1LC1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_15 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD1RE_0LE0RG_1LB0LA_0LG---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD1LE_0RE0LG_1RB0RA_0RG---_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3092_16 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RG_1RE0LD_1RC0RF_---0LD_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LG_1LE0RD_1LC0LF_---0RD_1LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_17 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LC1RD_1RB1LE_0RG0LA_0RE0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1RC1LD_1LB1RE_0LG0RA_0LE0RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_18 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RF0RD_0RE1RB_1LC---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LF0LD_0LE1LB_1RC---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_19 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_0LG1LB_0RD1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_0RG1RB_0LD1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_20 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_0RB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_0LB0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_21 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_1LG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_1RG0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_22 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB0RE_1RB1LA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB0LE_1LB1RA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_23 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB0RE_1RB1LE_0LG---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB0LE_1LB1RE_0RG---_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3092_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE0LD_1LA1RE_0LC1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE0RD_1RA1LE_0RC1RG_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
