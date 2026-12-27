(* CTL7D_4880.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4880) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_00 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD1RG_1LE1LE_0LF0LE_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD1LG_1RE1RE_0RF0RE_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_01 : ~halts (TM_from_str "1RB1LG_1LB0LC_0LD1LD_1LE1LA_1RF0LD_0RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_0RD1RD_1RE1RA_1LF0RD_0LA0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_02 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1LE1LA_0LF---_1LA0LF_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_0LD0LB_1RE1RA_0RF---_1RA0RF_1LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_03 : ~halts (TM_from_str "1RB1LG_1LC0LB_0LF0RD_1RE1RD_1LB0RD_0LA0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_0RF0LD_1LE1LD_1RB0LD_0RA0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4880_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_1RE---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_1LE---_1LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4880_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4880_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LF1RD_---1RA_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RF1LD_---1LA_0RF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0LE0LG_1LA1LB_1RA1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0RE0RG_1RA1RB_1LA1LB_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4880_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB0RD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4880_09 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LF0LD_1LA1LD_1RC1RE_0RA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0RF0RD_1RA1RD_1LC1LE_0LA0LA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4880_10 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LF0LD_1LA1LD_1RC1RE_1RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0RF0RD_1RA1RD_1LC1LE_1LC0LA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4880_11 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD0LC_1RE0LA_1LA1RF_0RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD0RC_1LE0RA_1RA1LF_0LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4880_12 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD0LC_1RE0LA_1LA1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD0RC_1LE0RA_1RA1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_0LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_0RA1RB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_14 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_1RC1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_1LC1RB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_15 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LE0RD_1RG1LA_1LF0LF_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1RE0LD_1LG1RA_1RF0RF_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_16 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LB_0RA0RE_1RF0LC_---0RB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RB_0LA0LE_1LF0RC_---0LB_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_17 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_0LB1LE_1LA0RC_0RE---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LE1RD_0RB1RE_1RA0LC_0LE---_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_18 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RC_1LF0RE_0RA1RD_0LA0LD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LC_1RF0LE_0LA1LD_0RA0RD_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_19 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RE1LE_1RB0LF_0LD1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LE1RE_1LB0RF_0RD1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_20 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_1RF1LE_1RB0LD_1RC1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_1LF1RE_1LB0RD_1LC1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_21 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_1LA0LC_1LF0RA_0LD0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RE_1RA0RC_1RF0LA_0RD0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_22 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1RC_0LB1LE_1RF0LD_1LA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1LC_0RB1RE_1LF0RD_1RA0LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_23 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RA_1RE0LD_1RF0RC_0LA---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LA_1LE0RD_1LF0LC_0RA---_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4880_24 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1RB1LE_1RF0LD_1RC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_1RD0LF_1LB1RE_1LF0RD_1LC0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
