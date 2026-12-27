(* CTL7D_4401.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4401) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD---_0LE0LG_1LA0RF_1RE0RD_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD---_0RE0RG_1RA0LF_1LE0LD_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RG1LA_1LA0RC_0LF1LE_0RD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LG1RA_1RA0LC_0RF1RE_0LD1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LA1LD_1LC0LF_1LB1RF_0RG0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_1RA1RD_1RC0RF_1RB1LF_0LG0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD---_1LA0LF_0LE1LF_0LD1RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD---_1RA0RF_0RE1RF_0RD1LG_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_04 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0LC_1LA0LB_1RF---_0RF1RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0RC_1RA0RB_1LF---_0LF1LG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_05 : ~halts (TM_from_str "1RB0LE_0RC1LE_0RD0LC_1LA0LE_1LC0LF_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_0LD0RC_1RA0RE_1RC0RF_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0RC_1LA0RB_0LE1LF_0LG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD0LC_1RA0LB_0RE1RF_0RG0RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LE1LD_1LC1RG_1RE1RF_0LC0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RE1RD_1RC1LG_1LE1LF_0RC0LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4401_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LC1LD_0RE1RD_1RG0RB_0RD---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RC1RD_0LE1LD_1LG0LB_0LD---_1RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_09 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RE1LD_1RE1LF_1RA1LF_1RC1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LE1RD_1LE1RF_1LA1RF_1LC1RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_10 : ~halts (TM_from_str "1RB0RA_0LC1RE_0RB1LD_1LC0RE_1LG0LF_---1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_0LB1RD_1RC0LE_1RG0RF_---1RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_11 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_0LE1LC_1RA1LB_1RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LF_0RE1RC_1LA1RB_1LG---_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RA0LD_1RA0LF_1RD0RG_1LC0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0LA0RD_1LA0RF_1LD0LG_1RC0RB_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_13 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LG0LD_1LE1LD_1LF---_1LC1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RG0RD_1RE1RD_1RF---_1RC1LF_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_14 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD0RF_1LE0LD_0LF0LD_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD0LF_1RE0RD_0RF0RD_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_15 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RA_1LB0LF_0LD0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LC0LA_1RE1LA_1RB0RF_0RD0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_16 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1LF_1LC1LE_0LD1LE_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1RF_1RC1RE_0RD1RE_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_17 : ~halts (TM_from_str "1RB0RE_1LB0RC_---0RD_1LE1RB_1LF1RA_1LG0LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_---0LD_1RE1LB_1RF1LA_1RG0RF_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_18 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD1LA_1LE1LB_---0LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1LD1RA_1RE1RB_---0RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_19 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LC0LD_1RA1LE_1LD0LD_0RF0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RC0RD_1LA1RE_1RD0RD_0LF0LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_0RA1LE_0LB0LC_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_0LA1RE_0RB0RC_1RE0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_21 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LC_0RF1LG_1LD1RF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RC_0LF1RG_1RD1LF_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4401_22 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LF0LD_1LE---_0LC1RB_1RB1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LG_1RF0RD_1RE---_0RC1LB_1LB1RD_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_23 : ~halts (TM_from_str "1RB1LA_0RC0LB_1LD0RG_0LE---_0LA1RF_1RE0RB_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1RD0LG_0RE---_0RA1LF_1LE0LB_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4401_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG0LD_1LE---_0RB0LF_0LG1LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG0RD_1RE---_0LB0RF_0RG1RD_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
