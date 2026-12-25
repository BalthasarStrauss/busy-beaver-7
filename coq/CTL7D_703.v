(* CTL7D_703.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 703) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RG0LD_1LE1LC_0RB1LE_1RE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LG0RD_1RE1RC_0LB1RE_1LE0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_---0LD_1RE1LD_1RA0LB_0RD1RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_---0RD_1LE1RD_1LA0RB_0LD1LE_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1LD_1LE0LD_1RA1LB_1LG1RF_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_---1RD_1RE0RD_1LA1RB_1RG1LF_0LG1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_703_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1LD_1LE1LB_1RA0RF_1RE0LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_---1RD_1RE1RB_1LA0LF_1LE0RF_0LD0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1LD_1LE1LG_1RA1RA_0RC1RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_---1RD_1RE1RG_1LA1LA_0LC1LE_0RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_05 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1LD_1RE1LB_1LF0LA_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_---1RD_1LE1RB_1RF0RA_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD0LB_0RE0LA_1RA---_1RB1RD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD0RB_0LE0RA_1LA---_1LB1LD_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD0LB_0RE0LA_1RA---_1RB1RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD0RB_0LE0RA_1LA---_1LB1LD_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_08 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LD_0RE0LG_1RA1LC_0RD1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD1RD_0LE0RG_1LA1RC_0LD1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE0LD_1LC1LA_1LF---_1RA1RF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE0RD_1RC1RA_1RF---_1LA1LF_1LB1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RD0LD_0RE0LA_0RF1RF_1LB1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0LD0RD_0LE0RA_0LF1LF_1RB1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_703_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LB_0RE0LA_---1RA_1RB1RD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD0RB_0LE0RA_---1LA_1LB1LD_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LC_1LE1LD_0LF1LG_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD0RC_1RE1RD_0RF1RG_1LA0RF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_703_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_0RE1RE_0LC1RA_---1RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_0LE1LE_0RC1LA_---1LD_1LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_14 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LG1LD_1RE1LC_1LF0LF_1RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RG1RD_1LE1RC_1RF0RF_1LA0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_15 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA1LD_0LE0LD_1LB1RA_---0RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA1RD_0RE0RD_1RB1LA_---0LG_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_703_16 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_1RA0LE_---1LD_1RD0RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD0RB_1LA0RE_---1RD_1LD0LF_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_17 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LD_0RE0LC_1RF---_1RA0RC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD0RD_0LE0RC_1LF---_1LA0LC_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_18 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---1RE_1RA1RF_0RB0LA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LD1RB_---1LE_1LA1LF_0LB0RA_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD1RC_1LF0LE_1LC1LE_0RA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD1LC_1RF0RE_1RC1RE_0LA1RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_703_20 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_0RB0LG_1LF0LE_1LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_0LB0RG_1RF0RE_1RA1LD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_703_21 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_0RB1LG_1LF0LE_1LA1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_0LB1RG_1RF0RE_1RA1LD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LB---_1LA1LC_1LC0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_1RB---_1RA1RC_1RC0LG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0RD_0LG1LC_1LA0LB_1LD0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0LD_0RG1RC_1RA0RB_1RD0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_703_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG0LD_0LE---_1RF0LG_0RB0RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG0RD_0RE---_1LF0RG_0LB0LF_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
