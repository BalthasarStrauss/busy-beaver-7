(* CTL7D_6234.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6234) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_00 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD---_0LD1RA_1LE1LD_0RG1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD---_0RD1LA_1RE1RD_0LG1RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6234_01 : ~halts (TM_from_str "1RB0RF_0RC0RE_0RD---_1RE1RD_1LF0RB_0RD0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_0LD---_1LE1LD_1RF0LB_0LD0RG_1RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_02 : ~halts (TM_from_str "1RB0RF_0RC1LC_0RD1LA_1LE0RF_0LE1RA_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_0LD1RA_1RE0LF_0RE1LA_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6234_03 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB1LC_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB1RC_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE1LF_0RB---_0RG0LD_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE1RF_0LB---_0LG0RD_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6234_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_0LE0LC_1RF1LC_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_0RE0RC_1LF1RC_0LA0LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_1RE1LF_0LF---_1LA0LC_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LG0RD_1LE1RF_0RF---_1RA0RC_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LD_1LE0LD_1LA1LG_1LD0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RD_1RE0RD_1RA1RG_1RD0LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_08 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD1RA_1LA0LE_1RF0LD_1LG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD1LA_1RA0RE_1LF0RD_1RG0LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LE0RF_1LC1RB_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RE0LF_1RC1LB_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6234_10 : ~halts (TM_from_str "1RB0RG_0RC1LC_0RD1LA_1LE1RE_0LE1RF_1RC---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_0LD1RA_1RE1LE_0RE1LF_1LC---_0LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6234_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD---_0RE1LA_1LF1RC_0LF1RE_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD---_0LE1RA_1RF1LC_0RF1LE_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_12 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RE1LD_1LB0LB_1RA0RF_0RA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0LE1RD_1RB0RB_1LA0LF_0LA1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_13 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0LE1RD_1RF1LF_0LA---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD1RA_0RE1LD_1LF1RF_0RA---_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LF1LD_1RE0LE_0RB0LE_0RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RF1RD_1LE0RE_0LB0RE_0LA1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_15 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD0RB_1RE0LE_1LE1LF_1RD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD0LB_1LE0RE_1RE1RF_1LD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_16 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RG0LD_1LE0LB_0LF---_0RC0LB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LC_0LG0RD_1RE0RB_0RF---_0LC0RB_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_17 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LC_1RG1RE_0LF0LC_---1RA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0LD1RC_1LG1LE_0RF0RC_---1LA_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_18 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD1RC_1LE0LA_0RG1LF_0LD1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1LD1LC_1RE0RA_0LG1RF_0RD1RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_19 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RF0LD_1LA1LC_1LD1RB_---1RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LF0RD_1RA1RC_1RD1LB_---1LG_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_20 : ~halts (TM_from_str "1RB1LB_1RC0RB_0RD1LA_0RE0LD_0LF---_1LF0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0LD1RA_0LE0RD_0RF---_1RF0RG_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_21 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RE_0RE0LF_1RC0RF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LE_0LE0RF_1LC0LF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_22 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_23 : ~halts (TM_from_str "1RB1LC_0RC1LA_0RD0RG_0RE1LG_1LF---_0LF1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_0LD0LG_0LE1RG_1RF---_0RF1LA_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6234_24 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RE_1RC0LF_0RD1LB_1LF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LE_1LC0RF_0LD1RB_1RF1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
