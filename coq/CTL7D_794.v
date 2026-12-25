(* CTL7D_794.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 794) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_00 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RA_0RF0LE_1LC1LE_1LG1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LA_0LF0RE_1RC1RE_1RG1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_01 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RD_1LE0LE_1RF0LD_0LB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LD_1RE0RE_1LF0RD_0RB0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_02 : ~halts (TM_from_str "1RB0RE_0LC---_0LD1LC_1RE0LG_0RF1LC_1LD0RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RD1RC_1LE0RG_0LF1RC_1RD0LC_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_794_03 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RC1LD_1RA0LB_0RF1RA_1LF1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LC1RD_1LA0RB_0LF1LA_1RF1LC_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_794_04 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RA1LD_1LC0RF_---1RA_1LD1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1LA1RD_1RC0LF_---1LA_1RD1RG_0RF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_794_05 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LB_0RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RB_0LD0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_06 : ~halts (TM_from_str "1RB0RE_0RC---_1LC1LD_0LE0LG_0RF1LF_1RA0LC_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RC1RD_0RE0RG_0LF1RF_1LA0RC_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RA_1LE1RG_1LB0LF_0RG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD1LA_1RE1LG_1RB0RF_0LG1RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RF_1LE0LC_1RA0LD_1RC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LF_1RE0RC_1LA0RD_1LC0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_794_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1RB_1LA1RG_0LD1LF_1LD0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD1LB_1RA1LG_0RD1RF_1RD0RA_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_10 : ~halts (TM_from_str "1RB0RE_0RC1RE_1RD1LC_1RE1LF_1LC0LG_---1LA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_1LD1RC_1LE1RF_1RC0RG_---1RA_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_794_11 : ~halts (TM_from_str "1RB0RE_1LC---_0LF0LD_1RE1LD_0RF0LG_0LG1RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RF0RD_1LE1RD_0LF0RG_0RG1LA_1LE0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_794_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1RG_1RF1LC_0RC0RD_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0RD_1RC1LG_1LF1RC_0LC0LD_1RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_13 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LB_1RA0LD_0RG1RA_1LB1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RB_1LA0RD_0LG1LA_1RB1RC_---1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_14 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD0LB_1LA0RC_1RG1RF_1LB0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LD0RB_1RA0LC_1LG1LF_1RB0LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_15 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RD0LB_1RG1LE_1RD1RF_---0RC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LD0RB_1LG1RE_1LD1LF_---0LC_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_1LE1LA_0RF1LB_---1RC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_1RE1RA_0LF1RB_---1LC_1RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_17 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RG1LA_---0RE_0LF1LE_1RC0LC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LG1RA_---0LE_0RF1RE_1LC0RC_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_18 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RE0LB_1LE0LB_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LE0RB_1RE0RB_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_19 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD0LB_0RA0LG_1RD1RF_0RB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD0RB_0LA0RG_1LD1LF_0LB0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_20 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_1LE0LF_1RA1LE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_1RE0RF_1LA1RE_1RG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_21 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_1LE1RA_1RF1RD_---1LA_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_1RE1LA_1LF1LD_---1RA_0RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RD1LB_1RF1RG_1LC---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LD1RB_1LF1LG_1RC---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LG1LD_0RB0RG_0RF---_1RC1LD_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RG1RD_0LB0LG_0LF---_1LC1RD_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_794_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LG_1RF---_1RB0LF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RG_1LF---_1LB0RF_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
