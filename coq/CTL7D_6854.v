(* CTL7D_6854.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6854) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_00 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RD0RB_0LE0LG_1LF1LE_1RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LD0LB_0RE0RG_1RF1RE_1LA0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_01 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LC1LD_1RB1RE_0LG0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RC1RD_1LB1LE_0RG0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RC_1LB1RD_0LG1LF_0LA1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LC_1RB1LD_0RG1RF_0RA1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_03 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD---_0LE0RA_0LB1LF_1LG1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD---_0RE0LA_0RB1RF_1RG1RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_04 : ~halts (TM_from_str "1RB1RB_1LA1RC_1LD0LF_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1LC_1RD0RF_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_05 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_06 : ~halts (TM_from_str "1RB1RB_1LC0LG_---1LD_1LE1LD_0RF0LB_1RA0LG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_---1RD_1RE1RD_0LF0RB_1LA0RG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_07 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_1LE1LD_1RF1LG_1LA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_1RE1RD_1LF1RG_1RA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_08 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_1LA1RE_0LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_1RA1LE_0RC1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_09 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LG_---1RF_1LA1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RG_---1LF_1RA1LE_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_10 : ~halts (TM_from_str "1RB1RB_1LC1LF_1RD1LB_0RA1RE_---0LB_0LC1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RF_1LD1RB_0LA1LE_---0RB_0RC1LG_0LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_11 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0LG_1LE1LD_1RF0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0RG_1RE1RD_1LF0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6854_12 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1RE0LD_1LB0RC_0RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1LD0LG_1LE0RD_1RB0LC_0LA0RE_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_13 : ~halts (TM_from_str "1RB1RB_1RC0LG_0LD0LB_1LE1LD_1RF0LC_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RG_0RD0RB_1RE1RD_1LF0RC_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_14 : ~halts (TM_from_str "1RB1RB_1RC1RC_1LD1LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LC_1RD1RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_15 : ~halts (TM_from_str "1RB1RB_1RC1RC_1LD1LG_1LE1LD_1RF0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LC_1RD1RG_1RE1RD_1LF0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6854_16 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RA_0LE1LD_0RA0LF_0LG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1LA_0RE1RD_0LA0RF_0RG0LC_---1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6854_17 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LF_0RE1RE_1LE1LC_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD0RF_0LE1LE_1RE1RC_1LA0RF_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_18 : ~halts (TM_from_str "1RB1RC_0LA1RA_1LD0LC_1LE0LC_1RF0RG_0LB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LA_1RD0RC_1RE0RC_1LF0LG_0RB0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_19 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_0RF0LB_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_0LF0RB_1RD1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_20 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0LD_1LE0RA_0LF0LE_0RG1RA_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0RD_1RE0LA_0RF0RE_0LG1LA_1LG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_21 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0LA1LE_0RC0LF_0RC0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0RA1RE_0LC0RF_0LC0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6854_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RE_1LE1RC_0RG0LF_0LG1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LE_1RE1LC_0LG0RF_0RG1LF_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_23 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RG_0LE0LF_1RC0LD_1LE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD0LG_0RE0RF_1LC0RD_1RE0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6854_24 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_0LA1LE_0RC0LB_---1LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LA_0RA1RE_0LC0RB_---1RG_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
