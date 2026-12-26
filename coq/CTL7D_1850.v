(* CTL7D_1850.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1850) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1850_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD1RC_1RE0LD_0RB0RC_1RG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RD1LC_1LE0RD_0LB0LC_1LG0RE_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RB0LD_1LE0LC_1RF1RG_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LB0RD_1RE0RC_1LF1LG_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RD0LC_1LE0RD_1RA0LE_1RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LD0RC_1RE0LD_1LA0RE_1LD0LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1850_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RG1LD_1LE1LG_1LF1LF_1RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LG1RD_1RE1RG_1RF1RF_1LB0RC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_1LE0LF_0RA0LE_1RA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---0RD_1RE0RF_0LA0RE_1LA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LB_1RA0RB_0LD0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RB_1LA0LB_0RD0LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1850_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA1LD_0LE0LD_0RF1LC_1RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA1RD_0RE0RD_0LF1RC_1LA0LD_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LC0RD_1RA0LE_0RF0LD_1LD1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RC0LD_1LA0RE_0LF0RD_1RD1LC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LC0RD_1RA0LE_0RF0LD_1LD1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RC0LD_1LA0RE_0LF0RD_1RD1LC_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LC0RD_1RA0LE_0RF0LD_1LD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RC0LD_1LA0RE_0LF0RD_1RD1LC_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_1LE1LC_1RA0LA_0RB---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RB_1RE1RC_1LA0RA_0LB---_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_1RE1LF_0RA1RE_1LE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RB_1LE1RF_0LA1LE_1RE0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG0RG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG0RG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG0RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG0LC_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG0RC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG0LC_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_16 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_17 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RB_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LB_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LD_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LD_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_20 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_21 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LB_1LE1LA_0RA---_1RA0LB_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD1RB_1RE1RA_0LA---_1LA0RB_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_22 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LB_1RE1LA_1RA---_1RA0LB_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD1RB_1LE1RA_1LA---_1LA0RB_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1850_23 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_0LC1LB_0RF1LB_1RA0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_0RC1RB_0LF1RB_1LA0LC_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1850_24 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LE---_0RA0LB_0RG0RD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_1RE---_0LA0RB_0LG0LD_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
