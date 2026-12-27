(* CTL7D_4294.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4294) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_1LC0LB_1RF0LG_1RB0RF_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0RD_1RC0RB_1LF0RG_1LB0LF_1RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4294_01 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0LG_---0LE_1RF0LF_1RG0RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0RG_---0RE_1LF0RF_1LG0LA_1RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RE_1RB1LB_0RG0LF_1LE0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LE_1LB1RB_0LG0RF_1RE0RF_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1RE0RA_1LF0RG_1LB0LE_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1LE0LA_1RF0LG_1RB0RE_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RG0LE_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LG0RE_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG1RC_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG1LC_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_0LE1RD_1RF1LC_1RB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_0RE1LD_1LF1RC_1LB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4294_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0RF0LE_0LD1LC_1RA0LF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_0LF0RE_0RD1RC_1LA0RF_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_08 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RB_1LE1RF_0LG0LB_0RG1RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LB_1RE1LF_0RG0RB_0LG1LA_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_09 : ~halts (TM_from_str "1RB---_1RC1RB_0LD0RE_1LF1LC_0RG1RC_0RB1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD0LE_1RF1RC_0LG1LC_0LB1RD_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4294_10 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_1RE0LC_1LG1RF_0LD1RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LD_1LE0RC_1RG1LF_0RD1LA_1LF0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_11 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE0LE_1LF1RA_1LC1LG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE0RE_1RF1LA_1RC1RG_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_12 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE0LE_1LF1RA_1LC1LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE0RE_1RF1LA_1RC1RG_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_13 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE0LE_1LF1RA_1LC1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE0RE_1RF1LA_1RC1RG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_14 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE1RB_1LF1RA_1LC1LG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE1LB_1RF1LA_1RC1RG_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_15 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE1RB_1LF1RA_1LC1LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE1LB_1RF1LA_1RC1RG_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_16 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE1RB_1LF1RA_1LC1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE1LB_1RF1LA_1RC1RG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_17 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0LF_1LE1RG_1LF0LG_1LC0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0LD0RF_1RE1LG_1RF0RG_1RC0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_18 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RE0LD_1LB1RB_1LD0RF_0RG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0LE0RD_1RB1LB_1RD0LF_0LG1RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_19 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_20 : ~halts (TM_from_str "1RB0LA_1RC0RB_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4294_21 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RF_0LA0LE_1LD1RC_0LB0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LF_0RA0RE_1RD1LC_0RB0LD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_22 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1LE0LD_0LF0LE_1RF0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LA_1RE0RD_0RF0RE_1LF0LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_23 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1RD_0RC1LF_1LD1LE_0LE1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1LD_0LC1RF_1RD1RE_0RE1RA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4294_24 : ~halts (TM_from_str "1RB0LB_0LC1LC_1RE1LD_1RA0RA_1RG0RF_0RB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1LE1RD_1LA0LA_1LG0LF_0LB1LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
