(* CTL7D_6880.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6880) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_00 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0LE_1LE0LC_0RD1LF_1RA1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0RE_1RE0RC_0LD1RF_1LA1LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_01 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LC0RD_---0RE_0RF0LG_1LF1LA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RC0LD_---0LE_0LF0RG_1RF1RA_0RE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LE_0RG0RC_1LF0RC_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1RE_0LG0LC_1RF0LC_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6880_03 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1LC_1RE0LC_0RB1RF_---1RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1RC_1LE0RC_0LB1LF_---1LA_0LB1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_04 : ~halts (TM_from_str "1RB1LA_0LB1LC_1RA1RD_1LD0LE_0RB1RF_0RG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1RC_1LA1LD_1RD0RE_0LB1LF_0LG---_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6880_05 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LC1LD_1RE1LG_0LA1RF_0RB1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RC1RD_1LE1RG_0RA1LF_0LB1LF_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6880_06 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LC1LD_1RE1LF_0RB1RE_---0LE_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RC1RD_1LE1RF_0LB1LE_---0RE_0RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_07 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LD1LE_1RF1LB_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RD1RE_1LF1RB_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_08 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_0RF1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_0LF1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_0LD1LE_0LF---_1LA0LE_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD1LG_0RD1RE_0RF---_1RA0RE_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LA_1LA1LG_0LC1RF_1LC1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RA_1RA1RG_0RC1LF_1RC1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_11 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RD1RC_0RE0RC_0LF0LB_0LA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LD1LC_0LE0LC_0RF0RB_0RA---_1LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RA0LD_0LB0LG_0LG0RF_1LE0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LA0RD_0RB0RG_0RG0LF_1RE0LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_---0RA_1LE0LC_1LF1LE_1RG0LD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_---0LA_1RE0RC_1RF1RE_1LG0RD_1RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1LE0RB_1RF0LC_0RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_0RE0RD_1RE0LB_1LF0RC_0LA0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6880_15 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD0LC_0RE1RF_1LC1RG_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD0RC_0LE1LF_1RC1LG_1RE1LB_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LG_0RE1RD_0RF1LB_1LF1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RG_0LE1LD_0LF1RB_1RF1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_17 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1RD_0LA1RG_1RF0LE_1RA---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD1LD_0RA1LG_1LF0RE_1LA---_0LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6880_18 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LD_0LE0RB_---0LA_1LE1LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0RD_0RE0LB_---0RA_1RE1RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_19 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RG_1LD1LE_1RF0LC_0RC0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LG_1RD1RE_1LF0RC_0LC0LA_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_20 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1RE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1LE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6880_21 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0LF_0LE0RA_0RA0LC_1RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0RF_0RE0LA_0LA0RC_1LG0LD_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_22 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_0RE0RF_1LF1RB_1LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0RF_0LE0LF_1RF1LB_1RC0RA_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6880_23 : ~halts (TM_from_str "1RB1LB_1LC0RB_1LG1LD_1LE0LA_0LF0LC_1RF1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LB_1RG1RD_1RE0RA_0RF0RC_1LF1LA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6880_24 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RA_0LB1LE_---1LF_1LG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LA_0RB1RE_---1RF_1RG0RG_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
