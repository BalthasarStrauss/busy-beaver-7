(* CTL7D_5784.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5784) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE0LD_0LB0LA_1RG0RF_0RA---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE0RD_0RB0RA_1LG0LF_0LA---_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1RC1LG_1RG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1LC1RG_1LG1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA1LD_0LB1RE_---0LF_0RA1LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1LA1RD_0RB1LE_---0RF_0LA1RF_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_03 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE1RC_1LB1RA_0RA0LG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RF0LD_0LE1LC_1RB1LA_0LA0RG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_04 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RD1LE_1RA0LC_---1LF_0LG1LD_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_0LD1RE_1LA0RC_---1RF_0RG1RD_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_05 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_0RG0RF_0RE0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_0LG0LF_0LE0LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5784_06 : ~halts (TM_from_str "1RB1RD_1LC0LA_1RE0LD_1RA0LC_0RF---_1RG0RF_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_1LE0RD_1LA0RC_0LF---_1LG0LF_0RB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_07 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LC1RA_0RE0RD_1LC1LG_1LG1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RC1LA_0LE0LD_1RC1RG_1RG1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1RE---_1LF0RG_1LE0RB_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1LE---_1RF0LG_1RE0LB_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_09 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1RE---_0RB0RE_1LG0RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1LE---_0LB0LE_1RG0LB_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_10 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RF_1LE0LA_1RD0LF_0RB0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LF_1RE0RA_1LD0RF_0LB0RG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1RD_1LE1RE_0RF0RE_0RC1LB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG1LD_1RE1LE_0LF0LE_0LC1RB_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5784_12 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RA0LD_0LB1LF_1RA1RG_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LA0RD_0RB1RF_1LA1LG_1LA0RC_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_13 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RE0LD_0LB1LG_0RA1RF_0LA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LE0RD_0RB1RG_0LA1LF_0RA---_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_14 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RG0LD_0RE1LB_1LD0RF_---1RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1LG0RD_0LE1RB_1RD0LF_---1LA_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5784_15 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RF1LD_0RE1LG_1RF1RA_0LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LF1RD_0LE1RG_1LF1LA_0RG0LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_16 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_0RE1LD_1RA0LD_0LG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_0LE1RD_1LA0RD_0RG0LE_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LA_0LD0RF_1RG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_0RB0RA_0RD0LF_1LG1LD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5784_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RD1LD_0LE0RC_1RA0LG_---1RE_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0LD1RD_0RE0LC_1LA0RG_---1LE_0RE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_19 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LE1LG_1LC1RA_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RE1RG_1RC1LA_1RA0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_20 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LB1LD_1RA0LE_---1RF_0RG0LB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RB1RD_1LA0RE_---1LF_0LG0RB_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LG0LD_1RE---_0RB0LC_1LE0RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RG0RD_1LE---_0LB0RC_1RE0LA_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_22 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_1RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD1LA_1RB1RE_0LF0LB_1LD1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_23 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LC_0RE0LC_1RG0RF_0LD---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RC_0LE0RC_1LG0LF_0RD---_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5784_24 : ~halts (TM_from_str "1RB1RE_1RC1LA_0LD0LF_1LC1LB_1LD0RE_0LG0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_0RD0RF_1RC1RB_1RD0LE_0RG0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
