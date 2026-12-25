(* CTL7D_047.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 47) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_047_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RD0RA_1LA0LF_1RC1RG_1LD1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LD0LA_1RA0RF_1LC1LG_1RD1LC_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_1LC1LA_---1LD_1LC1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LE0RD_1RC1RA_---1RD_1RC1LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_03 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1LD_0LB0LA_0RG0RF_0RF0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1RD_0RB0RA_0LG0LF_0LF0LC_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_04 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1LD_0LB0LA_1RG0RF_0RF0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1RD_0RB0RA_1LG0LF_0LF0LC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_047_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD0LD_1LE0RB_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LD0RD_1RE0LB_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_06 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1RC_0RF0LE_1LC0RD_1LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA1LC_0LF0RE_1RC0LD_1RB1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_07 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1RC_0RF0LE_1LC0RD_1LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA1LC_0LF0RE_1RC0LD_1RE1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LC0LD_1LA0LF_1RF1RG_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RC0RD_1RA0RF_1LF1LG_0LB0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LF0RA_1RE---_0RB0RA_0RC0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RF0LA_1LE---_0LB0LA_0LC0RG_1RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LF0RA_1RE---_0RB0RA_0RE0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RF0LA_1LE---_0LB0LA_0LE0RG_1RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_047_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD0LB_0RB1LB_0RG1RF_1LA1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD0RB_0LB1RB_0LG1LF_1RA1LB_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD0RA_1LA1LF_1RC1RA_---0LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD0LA_1RA1RF_1LC1LA_---0RG_0RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD1RC_1LA1LE_0RA0LF_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD1LC_1RA1RE_0LA0RF_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_047_14 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LD0LC_0RE1LB_0RF---_1RC1RF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0RD0RC_0LE1RB_0LF---_1LC1LF_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_15 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RA0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LA0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_16 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_17 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_18 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD1LC_1LE0RA_---0LF_1LC0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD1RC_1RE0LA_---0RF_1RC0RA_0LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_19 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RA_0LB1LA_0RF1RC_0RG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LE0LA_0RB1RA_0LF1LC_0LG1LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_047_20 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0LA1LD_0RF1RE_1LE1RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0RA1RD_0LF1LE_1RE1LG_0LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_047_21 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0LA1LD_0RF1RE_1RG0LE_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0RA1RD_0LF1LE_1LG0RE_0LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_047_22 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0LA1LD_0RF1RE_1RG1RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0RA1RD_0LF1LE_1LG1LG_0LB1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_23 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0LG_1RE0LA_0RF0RC_1RF1RB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0RG_1LE0RA_0LF0LC_1LF1LB_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_047_24 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RF_1LE0LA_1RC1LC_1RG0RA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LF_1RE0RA_1LC1RC_1LG0LA_1LC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
