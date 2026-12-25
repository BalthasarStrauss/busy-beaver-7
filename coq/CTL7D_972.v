(* CTL7D_972.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 972) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_---0LD_1RE0LE_1RF0LB_1LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---0RD_1LE0RE_1LF0RB_1RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_01 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LE1LD_1LC1LE_1RF0LC_0RE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0RE1RD_1RC1RE_1LF0RC_0LE1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_02 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RB_1RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LB_1LG1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF1RG_1RG0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF1LG_1LG0RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_972_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_1RA0LB_1RE0RG_1LF1RF_0RC0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1LA0RB_1LE0LG_1RF1LF_0LC0RA_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_05 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1RA_0RF1LB_1LF0LE_1LB0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD1LA_0LF1RB_1RF0RE_1RB0LG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_06 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA---_1RE1LD_1RF1LB_1LD0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RA---_1LE1RD_1LF1RB_1RD0RA_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0RG_1LE0LF_0LF0LD_1LB0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA0LG_1RE0RF_0RF0RD_1RB0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_08 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0LE_1RF0LE_1LC1LD_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0RE_1LF0RE_1RC1RD_1LG0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_09 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD---_1RA1LE_1RG0LD_1LD0LE_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD---_1LA1RE_1LG0RD_1RD0RE_0LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_10 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_0RC1RE_1LB1LE_0LF1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_0LC1LE_1RB1RE_0RF1LA_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_11 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RA_1RA0LE_0LD0LF_1RF1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LA_1LA0RE_0RD0RF_1LF1RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_12 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_1RA0LE_1LD0LD_1LC1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LF_1LA0RE_1RD0RD_1RC1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_972_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD1RF_1LE1RA_0LB1RB_0RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1LD1LF_1RE1LA_0RB1LB_0LG0RA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_14 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_0RF1LB_1LF0LE_1LB0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_0LF1RB_1RF0RE_1RB0LG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_15 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1LD_1RE0LC_0RA1LD_1RG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1RD_1LE0RC_0LA1RD_1LG---_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_16 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE0LC_1RF0LC_0RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE0RC_1LF0RC_0LG0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_17 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_0LC0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RE0RD_0RC0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_972_18 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RC1LD_1RA0LB_0RF1RA_1LF1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LC1RD_1LA0RB_0LF1LA_1RF1LC_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_972_19 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RB_0RD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LB_0LD1LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_20 : ~halts (TM_from_str "1RB0RE_0LC0RG_---1LD_0LE1LD_1RF0LF_1RG0LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_---1RD_0RE1RD_1LF0RF_1LG0RB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_21 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LG1LD_1LE0RD_0LF0LD_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RG1RD_1RE0LD_0RF0RD_1RA0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_22 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LC_1RA0LG_0LD0LF_1LE1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_1RD1RC_1LA0RG_0RD0RF_1RE1RA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_972_23 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_1RD1LE_1RA0LF_0LE1RC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LG_1LD1RE_1LA0RF_0RE1LC_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_972_24 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1LA_1LE0LD_1RA0LD_0RD0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD1RA_1RE0RD_1LA0RD_0LD0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
