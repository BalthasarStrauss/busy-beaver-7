(* CTL7D_6140.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6140) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD---_1LD0RA_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD---_1RD0LA_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_01 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RG_0RF0LE_0LA0LD_0RG---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LG_0LF0RE_0RA0RD_0LG---_1LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_02 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD0RG_1LE0RG_1LC1RA_---0LA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD0LG_1RE0LG_1RC1LA_---0RA_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_03 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1LA_1LE---_0LE1RA_0RC0RG_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1RA_1RE---_0RE1LA_0LC0LG_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_04 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD0RE_0LD1RE_1RF---_0RB0RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD0LE_0RD1LE_1LF---_0LB0LG_0LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_05 : ~halts (TM_from_str "1RB1LF_1LC0LB_0RD1LB_---0RE_1RA1LE_0RG1RF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_0LD1RB_---0LE_1LA1RE_0LG1LF_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC1RE_1LE0LF_1RE0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0RD_1LA1LE_0LF---_1LG0RC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LF0LD_1RA1RE_0RF---_1RG0LC_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RA_0RC0LD_0RB1RA_1LG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LA_0LC0RD_0LB1LA_1RG0RF_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_09 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RE_0RG1LC_1LA0RA_0LD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LE_0LG1RC_1RA0LA_0RD0RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_10 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0RF_1LE0LA_1LF1RD_1LA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0LF_1RE0RA_1RF1LD_1RA0RB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_11 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_0LE---_0RF1LE_0LF1LA_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0LB_0RE---_0LF1RE_0RF1RA_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6140_12 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD---_1LE1LA_0LE0RF_1LA0RD_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD---_1RE1RA_0RE0LF_1RA0LD_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_13 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD1LD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_14 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RC_1LD1RE_1LF0LE_1LG0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LC_1RD1LE_1RF0RE_1RG0LA_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_15 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RE_1LB1LF_1RC1RB_0LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LE_1RB1RF_1LC1LB_0RD1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LB1LD_1RA1RE_0RG1RF_---1RC_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RB1RD_1LA1LE_0LG1LF_---1LC_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6140_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_0RD0RA_1LG1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_0LD0LA_1RG1RF_1LG1RE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_18 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_---0RG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LA0RD_0LD1RE_1RB0RC_---0LG_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6140_19 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_1RF0RG_0LG---_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_1LF0LG_0RG---_0RF0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_20 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RE1LF_1LB0LA_1LE0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LE1RF_1RB0RA_1RE0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_21 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LD_1LE1LG_1LG1RF_---0RE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RD_1RE1RG_1RG1LF_---0LE_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_22 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_0RD0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_0LD0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_23 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RD_0RE0LD_0LC0RF_1RG---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LD_0LE0RD_0RC0LF_1LG---_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6140_24 : ~halts (TM_from_str "1RB1RC_0RC1LB_0LD0RG_1LE1LE_1RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_0RD0LG_1RE1RE_1LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
