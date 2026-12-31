(* CTL7D_7023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7023) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_00 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LF1RD_1LE---_1RC1LB_1RA0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1RF1LD_1RE---_1LC1RB_1LA0RE_0LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7023_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RC1LA_0LF0LE_0RD0LA_0LG---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LC1RA_0RF0RE_0LD0RA_0RG---_0RC1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_02 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD0RD_0RA1LE_0LG0LF_1LC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_0RD0LD_0LA1RE_0RG0RF_1RC0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7023_03 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RG0RD_1LF0LE_0RD---_0LB1LD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1LG0LD_1RF0RE_0LD---_0RB1RD_1LA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_04 : ~halts (TM_from_str "1RB0RB_1LC1RD_---1LA_1RF1RE_0LC0LG_1LE0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_---1RA_1LF1LE_0RC0RG_1RE0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_05 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RD1LB_1RE0LD_1LC1RF_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LD1RB_1LE0RD_1RC1LF_0LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7023_06 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1LC_1LE1RA_0RF1RE_---1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1RC_1RE1LA_0LF1LE_---1LG_0LA0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7023_07 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RF_1LE1LD_1RC0LD_1RG0RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LF_1RE1RD_1LC0RD_1LG0LF_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7023_08 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA1RE_1LC1RA_1RF1LE_1RG0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_0RA1LE_1RC1LA_1LF1RE_1LG0RG_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7023_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_0RD0RF_1RE0RA_1LF1RB_0RG0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_0LD0LF_1LE0LA_1RF1LB_0LG0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_10 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LA1LD_1LC---_1RG0LF_1LF1LB_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LE_1RA1RD_1RC---_1LG0RF_1RF1RB_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LC1LD_1RA1RB_0LD1LD_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RC1RD_1LA1LB_0RD1RD_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_12 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1RG_0RF1LE_0RF0LF_1LD1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1LG_0LF1RE_0LF0RF_1RD1RA_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7023_13 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0RD_1LA1LE_1LC---_1RC0RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0LD_1RA1RE_1RC---_1LC0LG_1LB0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7023_15 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1LB_1RE1LE_0RA1RG_0RC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RD1RB_1LE1RE_0LA1LG_0LC1LA_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_16 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA1LD_1RB---_1LE0RB_0LF1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA1RD_1LB---_1RE0LB_0RF1RG_0RD0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_17 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1LD_0LE1RA_1LF1LB_1RD0LD_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_---1RD_0RE1LA_1RF1RB_1LD0RD_1RD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_18 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RE1LD_0LC1LD_1RF1RE_0RA1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LE1RD_0RC1RD_1LF1LE_0LA1RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_19 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LC_0RE---_1LB0RF_1RA1LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RC_0LE---_1RB0LF_1LA1RG_1LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_20 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LA0RD_0RA1RE_1LB0RC_0LE1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RA0LD_0LA1LE_1RB0LC_0RE1LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_21 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LD1LC_0RE0RD_1RF0LB_---1RA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0RD1RC_0LE0LD_1LF0RB_---1LA_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_22 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_0RG0RC_1RC1LF_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_0LG0LC_1LC1RF_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_23 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RC_1LE0LA_1LA1LF_0LG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LC_1RE0RA_1RA1RF_0RG0RD_---1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7023_24 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LA_1LA0LG_1LF1RE_1LD1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RA_1RA0RG_1RF1LE_1RD1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
