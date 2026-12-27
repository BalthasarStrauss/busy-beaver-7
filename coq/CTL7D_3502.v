(* CTL7D_3502.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3502) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_00 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RB1RD_1RE---_1RF1RE_1LA0RC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LB1LD_1LE---_1LF1LE_1RA0LC_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_01 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RF1RD_1RE---_1RC0RG_1LG1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LF1LD_1LE---_1LC0LG_1RG1RG_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3502_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RE1LA_0RB---_1RF1LE_1RB0RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_0LE1RA_0LB---_1LF1RE_1LB0LA_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_0LE1LA_0RF---_1RA0LD_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_0RE1RA_0LF---_1LA0RD_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3502_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE1LD_1LB0RE_1LA0LF_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE1RD_1RB0LE_1RA0RF_1LG0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE1RD_1RE---_1LB0RC_1RA1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1LE1LD_1LE---_1RB0LC_1LA1RG_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_---1RE_0RD1LB_0RC1LG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LC_---1LE_0LD1RB_0LC1RG_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0LE1LF_1LC1LE_0LA0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0RE1RF_1RC1RE_0RA0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_08 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RE_1LB1LC_1LC1RF_0LF1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LE_1RB1RC_1RC1LF_0RF1LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_09 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD---_1RE1LF_1LD0RA_0LG0LD_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD---_1LE1RF_1RD0LA_0RG0RD_0LE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD---_0RE1RD_1LF1RB_1LG0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD---_0LE1LD_1RF1LB_1RG0RG_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_1LE1LG_1RF0LC_---0LB_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_1RE1RG_1LF0RC_---0RB_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3502_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD---_1LA1LD_0RF1RB_1RD0LD_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD---_1RA1RD_0LF1LB_1LD0RD_0RD1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_13 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LD_1LD1LA_1RG1RF_1RA1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0RD_1RD1RA_1LG1LF_1LA1LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_14 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1RB_1RE0RE_1LF0RA_1LA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD1LB_1LE0LE_1RF0LA_1RA0RE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_15 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RE_0LB---_1RF1RD_0LA0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LE_0RB---_1LF1LD_0RA0LA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_16 : ~halts (TM_from_str "1RB0LG_0RC1LB_0LD1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_0RD1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_17 : ~halts (TM_from_str "1RB0LG_1LC---_1LF0LD_1LE0RF_1RC1LA_1RE1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RF0RD_1RE0LF_1LC1RA_1LE1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1LB_1LC0RE_1RC0RF_---0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD1RB_1RC0LE_1LC0LF_---0RE_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_19 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE1RB_1RF---_1RB0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE1LB_1LF---_1LB0RG_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1RA0LE_1RF1RA_1LA0LB_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_1LA0RE_1LF1LA_1RA0RB_1RF1RF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1RA1LF_1RD0RE_0LA0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0RD_1LA1RF_1LD0LE_0RA0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LD_1LA0LC_0LC0RF_0RB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RD_1RA0RC_0RC0LF_0LB1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3502_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LC1LA_1RA1LF_1RB0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1RD_1RC1RA_1LA1RF_1LB0LC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3502_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_1LE0LD_0LC0RB_0RA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF0RD_1RE0RD_0RC0LB_0LA0LD_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
