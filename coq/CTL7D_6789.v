(* CTL7D_6789.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6789) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_00 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6789_01 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LD0LC_1RE0LD_0RG0RF_0LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1RD0RC_1LE0RD_0LG0LF_0RG---_1LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_02 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0LG_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0RG_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_03 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD1LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD1RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_04 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD1LG_1LE1LD_1RF0LC_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD1RG_1RE1RD_1LF0RC_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD1LG_1LE1LD_1RF0LC_1LA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD1RG_1RE1RD_1LF0RC_1RA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_06 : ~halts (TM_from_str "1RB1RB_1RC1RC_1LD0LF_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LC_1RD0RF_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_07 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LA0RB_0LF0RF_1LC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD1RE_1RA0LB_0RF0LF_1RC0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_08 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0RE_1LD1LA_---0RF_0RD0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD0LE_1RD1RA_---0LF_0LD0RD_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_09 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD0RG_0RE0RG_0RF0LF_1LF1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LB_0LD0LG_0LE0LG_0LF0RF_1RF1RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_10 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_1RA0LB_1LD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_1LA0RB_1RD0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_11 : ~halts (TM_from_str "1RB1RC_0LC1RE_1LD0RB_1LE0LG_1RF0RF_1RA1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_1RD0LB_1RE0RG_1LF0LF_1LA1RF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1LE1LF_0LA1LE_0RC0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1RE1RF_0RA1RE_0LC0RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6789_13 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD0RD_1LE0RC_1LF1LB_1RA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1RD0LD_1RE0LC_1RF1RB_1LA0RB_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_14 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RB_0LA0LE_1LD0LF_0LG---_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_1RD1LB_0RA0RE_1RD0RF_0RG---_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6789_15 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD0LF_1LE1LB_1LD1LC_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0LD0RF_1RE1RB_1RD1RC_1LA0RF_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_16 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RC_0LE1RE_---0RA_1LG0LF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LC_0RE1LE_---0LA_1RG0RF_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_17 : ~halts (TM_from_str "1RB1RC_1LA0LA_1RB1RD_1LE0RF_1LD1LC_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1LB1LD_1RE0LF_1RD1RC_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_18 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_1RA1LB_1LA0RD_1LB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_1LA1RB_1RA0LD_1RB1LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_19 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RB0LA_1LB0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LB0RA_1RB0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_20 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RE0LA_1LB0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LE0RA_1RB0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_21 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB0LD_1LA1LE_0LF1LG_0RB1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB0RD_1RA1RE_0RF1RG_0LB1RE_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_22 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB0LD_1LA1LE_0LF1LG_0RB1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB0RD_1RA1RE_0RF1RG_0LB1LD_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6789_23 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE1RF_0LF0LE_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LA0RD_1RE1LF_0RF0RE_1LA1LG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6789_24 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RF1LD_1RA0LE_1RD1LD_---0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LF1RD_1LA0RE_1LD1RD_---0LG_1RB0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
