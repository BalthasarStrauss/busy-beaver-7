(* CTL7D_4398.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4398) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LB_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RB_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_1LE---_0LG1LF_1RB0LD_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LA_1RE---_0RG1RF_1LB0RD_0LG0LC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_0RA0LA_1LF---_0LD1LE_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0RG_0LA0RA_1RF---_0RD1RE_1RG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RG1LD_1RA---_0LE1LF_0LC0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LG1RD_1LA---_0RE1RF_0RC0RF_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RC_1LD0RA_0LA1LA_1LG---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LC_1RD0LA_0RA1RA_1RG---_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_05 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1LD_1RE0LA_1LC1RA_1RA1LA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_---1RD_1LE0RA_1RC1LA_1LA1RA_1LE0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_06 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RA_1LE---_1RG0RA_0RC1LF_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LA_1RE---_1LG0LA_0LC1RF_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_07 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0LA_0LE0LC_1RA0LC_0RE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0RA_0RE0RC_1LA0RC_0LE0RG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LB_0RE1LC_0RF1RA_0LA1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RB_0LE1RC_0LF1LA_0RA1LE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LD_1LA0RE_1RC1LA_0LG1LF_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RD_1RA0LE_1LC1RA_0RG1RF_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_10 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0RE1LC_1LA0RC_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0LE1RC_1RA0LC_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4398_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_0LE1RE_0RF1LC_0LD0RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_0RE1LE_0LF1RC_0RD0LB_0RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LA0RD_0LE1LE_0RF1LA_1RC1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RA0LD_0RE1RE_0LF1RA_1LC1RF_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_13 : ~halts (TM_from_str "1RB0RA_1RC0RB_0LD0RF_---0RE_1LE0LF_1LG0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_0RD0LF_---0LE_1RE0RF_1RG0RC_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_14 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LF0LD_1RE0LG_1RA0RE_---1LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_1RF0RD_1LE0RG_1LA0LE_---1RD_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_15 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE0RD_---0RB_0LF1RB_1LG0LD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE0LD_---0LB_0RF1LB_1RG0RD_1LD0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_16 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LD0LB_0LE1RD_0RF0LB_0RG---_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RD0RB_0RE1LD_0LF0RB_0LG---_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_17 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LB_1RE0RA_0RE1RC_1LG0LD_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RB_1LE0LA_0LE1LC_1RG0RD_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_18 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD0LB_1LA0LA_0RE1RF_1RC---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RD0RB_1RA0RA_0LE1LF_1LC---_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4398_19 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RA1LD_1RE0RE_1LD1RF_1RA1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LA1RD_1LE0LE_1RD1LF_1LA1RB_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_20 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1RA1LE_1LD1LB_0RB1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1LA1RE_1RD1RB_0LB1LC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_21 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RD_1RE0RB_0LF0LG_---1LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1LD_1LE0LB_0RF0RG_---1RA_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_22 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_1RE1LD_---1RC_0RD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF0LD_1LE1RD_---1LC_0LD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4398_23 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LC_0RE1RG_1RB---_0RF0RE_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RC_0LE1LG_1LB---_0LF0LE_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4398_24 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RG_0RF0RD_0LA0RB_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LE_0RA1LG_0LF0LD_0RA0LB_0RD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
