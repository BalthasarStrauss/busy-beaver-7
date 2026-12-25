(* CTL7D_688.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 688) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_00 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RG_0RF0LE_1LD1LF_1LE1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LG_0LF0RE_1RD1RF_1RE1LA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_01 : ~halts (TM_from_str "1RB0RF_0LC---_0RA1LD_0LE1LF_1LC0RG_1RE1RC_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0LA1RD_0RE1RF_1RC0LG_1LE1LC_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_688_02 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LD_1LE1LC_0RF0LF_1RC1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RD_1RE1RC_0LF0RF_1LC1LG_0LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_0LE0LD_1RE0RA_0RG0LG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_0RE0RD_1LE0LA_0LG0RG_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_04 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1RE1LG_0RG1RA_1RD0RD_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1LE1RG_0LG1LA_1LD0LD_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_05 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_1RF0LE_1LC1LE_1RA0RG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_1LF0RE_1RC1RE_1LA0LG_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_06 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0LD_1LC1LE_1RA0LD_1RG0RE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE0RD_1RC1RE_1LA0RD_1LG0LE_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_07 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1LD_1LC0LA_0LF0LC_1RG1RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE1RD_1RC0RA_0RF0RC_1LG1LD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_08 : ~halts (TM_from_str "1RB0RF_0LC---_1RA0RD_1LE1RC_1LF1LD_1LG0LF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA0LD_1RE1LC_1RF1RD_1RG0RF_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_09 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_0LE1LG_1LC0LE_1LC1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_0RE1RG_1RC0RE_1RC1LF_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_10 : ~halts (TM_from_str "1RB0RF_0LC---_1RC1LD_1LE1RA_0LC0LE_1LE1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LC1RD_1RE1LA_0RC0RE_1RE1LG_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_11 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1LD_1LE1LC_1LB1LG_0RG1RF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LF1RD_1RE1RC_1RB1RG_0LG1LF_0LD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_12 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_1LE0RG_0LF1LA_1RC1LD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LG0RD_1RE0LG_0RF1RA_1LC1RD_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_13 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB0RA_1RE1RF_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB0LA_1LE1LF_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_14 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1RA0RA_---1LC_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1LA0LA_---1RC_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_15 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1RA0RC_---0RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1LA0LC_---0LA_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_688_16 : ~halts (TM_from_str "1RB0RF_0LC0LB_1LE1RD_1LB---_1RA0RG_1LG0RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_1RE1LD_1RB---_1LA0LG_1RG0LG_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_688_17 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE1RD_1LB---_0RF1RC_1RG0RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_1LE1LD_1RB---_0LF1LC_1LG0LE_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_688_18 : ~halts (TM_from_str "1RB0RF_0LC0LD_0LD1LC_1RE1LD_1LF1RG_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_0RD1RC_1LE1RD_1RF1LG_1LA1RF_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_688_19 : ~halts (TM_from_str "1RB0RF_0LC0LD_0LD1LC_1RE1LD_1RF1RG_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_0RD1RC_1LE1RD_1LF1LG_1LA1RF_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_20 : ~halts (TM_from_str "1RB0RF_0LC0LD_0LE1LD_0LB1LB_1RF---_1RG0RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_0RE1RD_0RB1RB_1LF---_1LG0LG_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_21 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RE1LA_0LC1LD_0RE1RF_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1LE1RA_0RC1RD_0LE1LF_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_688_22 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RC1RD_1LB---_1LF0LG_1RA0RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0LC1LD_1RB---_1RF0RG_1LA0LB_1RE0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_23 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RE0LD_0LB---_1RF1LG_0RG0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0LE0RD_0RB---_1LF1RG_0LG0LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_688_24 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LD1LB_1RE1LA_---0RA_0RC1LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_1RD1RB_1LE1RA_---0LA_0LC1RG_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
