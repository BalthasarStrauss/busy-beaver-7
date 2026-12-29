(* CTL7D_6253.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6253) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD1LF_0LA1LE_1LD0LE_0RB0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RD1RF_0RA1RE_1RD0RE_0LB0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0LD1RA_0RB1LF_0LG0LB_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0RD1LA_0LB1RF_0RG0RB_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1LA_1RB1LE_0LC1RB_0RF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RF1RA_1LB1RE_0RC1LB_0LF0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1LA_0LG1RB_---1LF_1LD1LC_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1RA_0RG1LB_---1RF_1RD1RC_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_05 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1RB_0LE0LF_0RB1LA_---0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD1LB_0RE0RF_0LB1RA_---0RE_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_06 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RG_1RA0LF_0RD---_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LG_1LA0RF_0LD---_0LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6253_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE1LD_1LE0RD_1RF---_1LA1RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LE1RD_1RE0LD_1LF---_1RA1LC_0RA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RC_1RB1RE_1RF---_1LG1RD_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LC_1LB1LE_1LF---_1RG1LD_0LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_09 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD1RE_0LF1LE_1LA0RC_0RF1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD1LE_0RF1RE_1RA0LC_0LF1LC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_0LE1LB_1LA0LG_1LG1RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_---0RD_0RE1RB_1RA0RG_1RG1LA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6253_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LB_1LF0LG_1RA1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RB_1RF0RG_1LA1RB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_1RA1LA_1LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_1LA1RA_1RC0LA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RC_1LF---_0LC0LE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LC_1RF---_0RC0RE_1RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LB_1LE0LC_1LF---_1LA1LB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RB_1RE0RC_1RF---_1RA1RB_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_15 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD0RA_1LD0RE_---1LF_0LA1LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_0LD0LA_1RD0LE_---1RF_0RA1RA_1RG0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_16 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0LD_1LE0LG_1LC0LG_1LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RF0RD_1RE0RG_1RC0RG_1RA0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6253_17 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LC_0RE1LG_0RF---_0RB1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD1RC_0LE1RG_0LF---_0LB1LB_1RD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_18 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA---_0RE1LA_1LG0RF_0RD0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA---_0LE1RA_1RG0LF_0LD0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_19 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD---_0RE0RB_0RF1LA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD---_0LE0LB_0LF1RA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6253_20 : ~halts (TM_from_str "1RB0RC_0RC1LD_0RD1LG_0RE1LA_1LF1RC_0LF1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_0LD1RG_0LE1RA_1RF1LC_0RF1LE_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_21 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LG0LD_1LE---_0LF0RA_0RA1LC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_0RG0RD_1RE---_0RF0LA_0LA1RC_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_22 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_0RB0RD_1LG0RD_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_0LB0LD_1RG0LD_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_23 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RE0RF_0RB1LA_0RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LE0LF_0LB1RA_0LG0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6253_24 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LC0RA_0RE0RB_0RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RC0LA_0LE0LB_0LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
