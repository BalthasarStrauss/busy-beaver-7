(* CTL7D_3598.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3598) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_0LE1LC_0LA0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_0RE1RC_0RA0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE1LD_1LB1LC_1RA0RA_---1RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LE1RD_1RB1RC_1LA0LA_---1LG_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_02 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0LD_1RB1LC_1RF0RA_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0RD_1LB1RC_1LF0LA_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3598_03 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1LB_1RE0LF_0RD1RA_1LG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1RB_1LE0RF_0LD1LA_1RG1LE_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_04 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LE1LD_1LA0RG_0RA1LF_0LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_0RE1RD_1RA0LG_0LA1RF_0RC0RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---1LG_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_06 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_07 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RF1RD_1RA0LE_0LB1LE_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LF1LD_1LA0RE_0RB1RE_0LA0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_08 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RF_1LE1RG_0LF0RE_1LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LF_1RE1LG_0RF0LE_1RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_09 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB1RA_1RE0LB_0RA0RF_1RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB1LA_1LE0RB_0LA0LF_1LG0RD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_10 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RB_1LE0LB_1LF1LD_0RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LB_1RE0RB_1RF1RD_0LA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_11 : ~halts (TM_from_str "1RB1RC_1RC1RE_0RD0RE_0LE0RA_1LF---_0LG0LC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LE_0LD0LE_0RE0LA_1RF---_0RG0RC_0RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_12 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RE0LE_1RB0LD_1RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LE0RE_1LB0RD_1LA1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_13 : ~halts (TM_from_str "1RB1RC_1RC1RG_1RD0RC_1RE0RA_1LF0LE_1RD0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1LD0LC_1LE0LA_1RF0RE_1LD0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_14 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA0LB_1RE1LD_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA0RB_1LE1RD_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_15 : ~halts (TM_from_str "1RB1RD_0LC1LA_1RA1LB_0LG0RE_1RC1RF_1LC1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RA_1LA1RB_0RG0LE_1LC1LF_1RC1LG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_16 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LC_1LE0RG_1LF0LD_1LG1LF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0RC_1RE0LG_1RF0RD_1RG1RF_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_17 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0LG_0LE---_1LF0RA_1RF0LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD0RG_0RE---_1RF0LA_1LF0RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3598_18 : ~halts (TM_from_str "1RB1RD_1LC0LA_---1RA_1LE1RG_1RC0LF_1RB1LF_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_---1LA_1RE1LG_1LC0RF_1LB1RF_0RG0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_19 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LA0LD_1RE0LG_0RC0RF_1RA---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1RA0RD_1LE0RG_0LC0LF_1LA---_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_20 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_0RA1RE_0RB0LF_---0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_0LA1LE_0LB0RF_---0RG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_21 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_1LE0LG_1RF0RE_---1RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD0RC_1RE0RG_1LF0LE_---1LB_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_22 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LD_1LC0RE_1RC0LF_0LG---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RD_1RC0LE_1LC0RF_0RG---_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_23 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB1LD_1LA0LC_1RA0RF_0RG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB1RD_1RA0RC_1LA0LF_0LG0RE_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3598_24 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_0RE0RG_---1RF_1LD1RF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_0LE0LG_---1LF_1RD1LF_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
